/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.TensorIdentity.Derived
import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Derived
import TauCeti.Algebra.Coalgebra.Comodule.Induced.Fixed
import TauCeti.Algebra.Coalgebra.Comodule.Induced.Injective
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# First cohomology of induced comodules

Let `B → G` be a homomorphism of flat affine groups over a commutative ring, and let `V` be a
representation of `B`. In degree one, vanishing of cohomology passes from `V` to the induced
representation without any condition on the higher derived functors of induction: if
`H¹(B, V) = 0`, then `H¹(G, Ind V) = 0`. For a flat tensor factor, the tensor identity gives the
same statement with coefficients: if `H¹(B, X ⊗ V) = 0` for a representation `X` of `G`, then
`H¹(G, X ⊗ Ind V) = 0`.

In terms of the spectral sequence `Hⁱ(G, Rʲ Ind V) ⇒ Hⁱ⁺ʲ(B, V)`, this is the injectivity of the
edge map `H¹(G, Ind V) → H¹(B, V)`. In higher degrees the corresponding statement needs the
acyclicity of `V` for induction (`BialgHom.cohomologyInducedIsoOfRightAcyclic`).

## Main results

* `BialgHom.isZero_cohomology_one_induced`: `H¹(B, V) = 0` implies `H¹(G, Ind V) = 0`.
* `BialgHom.isZero_cohomology_one_tensor_induced`: `H¹(B, X ⊗ V) = 0` implies
  `H¹(G, X ⊗ Ind V) = 0`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.4.5 and I.4.8.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.Comodule TauCeti.Comodule.Cohomology
open scoped TensorProduct

namespace BialgHom

universe u v w y

section Ring

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [Bialgebra R C] [Module.Flat R C]
  {D : Type w} [Semiring D] [Bialgebra R D] [Module.Flat R D] (f : C →ₐc[R] D)

/-- **Induction preserves the vanishing of first cohomology.** If `H¹(B, V) = 0` for a
representation `V` of `B`, then `H¹(G, Ind V) = 0`. No acyclicity of `V` for induction is
assumed. -/
theorem isZero_cohomology_one_induced (V : ComoduleCat.{u, w, max u v w y} R D)
    (hV : IsZero (cohomology.{u, w, max u v w y} R D V 1)) :
    IsZero (cohomology.{u, v, max u v w y} R C
      ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V) 1) := by
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, v, max w y} R C
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} R D
  let := CoalgHom.preservesInjectiveObjects_inducedFunctor.{u, v, w, max u w y} f.toCoalgHom
  let ind := ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom
  let : PreservesLimitsOfSize.{0, 0} ind :=
    (ComoduleCat.inducedAdjunction.{u, v, w, max u w y} f.toCoalgHom).rightAdjoint_preservesLimits
  let : PreservesFiniteLimits ind := PreservesLimitsOfSize.preservesFiniteLimits ind
  -- Embed `V` in an injective `I`, with cokernel `Q`; then `Ind I` is injective.
  let S := ShortComplex.cokernelSequence (Injective.ι V)
  have hS : S.ShortExact := cokernelSequence_shortExact (Injective.ι V)
  have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under V))
  let F := S.map ind
  have hF : F.Exact ∧ Mono F.f :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono ind).1 inferInstance S hS
  have := hF.2
  let T := ShortComplex.cokernelSequence F.f
  have hT : T.ShortExact := cokernelSequence_shortExact F.f
  have : Injective T.X₂ := inferInstanceAs (Injective (ind.obj (Injective.under V)))
  -- The cokernel of `Ind V → Ind I` embeds into `Ind Q`.
  let φ : T.X₃ ⟶ F.X₃ := cokernel.desc F.f F.g F.zero
  have : Mono φ := hF.1.mono_cokernelDesc
  let fixC := ComoduleCat.fixedFunctor.{u, v, max u v w y} R C
  let fixD := ComoduleCat.fixedFunctor.{u, w, max u v w y} R D
  -- Vanishing gives an epimorphism on invariants, transported across induction.
  let e : ind ⋙ fixC ≅ fixD := f.inducedCompFixedFunctorIso.{u, v, w, max u w y}
  have : Epi (fixD.map S.g) := (fixD.epi_map_g_iff_isZero_rightDerived_one hS).2 <|
    hV.of_iso (rightDerivedFixedFunctorIso.{u, w, max v y} R D V 1)
  have hFepi : Epi (fixC.map F.g) := by
    -- Expose the composite functor's map to apply naturality.
    change Epi ((ind ⋙ fixC).map S.g)
    rw [← NatIso.naturality_2 e S.g]
    infer_instance
  have hcomp : fixC.map T.g ≫ fixC.map φ = fixC.map F.g := by
    rw [← fixC.map_comp]
    exact congrArg fixC.map (cokernel.π_desc F.f F.g F.zero)
  have : Mono (fixC.map φ) := inferInstance
  have hcompEpi : Epi (fixC.map T.g ≫ fixC.map φ) := hcomp.symm ▸ hFepi
  have : Epi (fixC.map φ) := epi_of_epi (fixC.map T.g) (fixC.map φ)
  have : IsIso (fixC.map φ) := isIso_of_mono_of_epi _
  have hep : Epi (fixC.map T.g) := (epi_comp_iff_of_isIso _ _).1 hcompEpi
  exact ((fixC.epi_map_g_iff_isZero_rightDerived_one hT).1 hep).of_iso
    (rightDerivedFixedFunctorIso.{u, v, max w y} R C (ind.obj V) 1).symm

end Ring

section Tensor

variable {R : Type u} [CommRing R] {C : Type v} [Semiring C] [HopfAlgebra R C] [Module.Flat R C]
  {D : Type w} [Semiring D] [Bialgebra R D] [Module.Flat R D] (f : C →ₐc[R] D)

/-- **The tensor form in degree one.** If `H¹(B, X ⊗ V) = 0` for a representation `X` of `G` and a
representation `V` of `B`, and `X` is flat over the base ring, then `H¹(G, X ⊗ Ind V) = 0`. -/
theorem isZero_cohomology_one_tensor_induced (X : ComoduleCat.{u, v, max u v w y} R C)
    [Module.Flat R X] (V : ComoduleCat.{u, w, max u v w y} R D)
    (hV : IsZero (cohomology.{u, w, max u v w y} R D ((ComoduleCat.tensorLeftFunctor
      ((ComoduleCat.corestrict f.toCoalgHom).obj X)).obj V) 1)) :
    IsZero (cohomology.{u, v, max u v w y} R C ((ComoduleCat.tensorLeftFunctor X).obj
      ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V)) 1) :=
  (f.isZero_cohomology_one_induced.{u, v, w, y} _ hV).of_iso
    ((cohomologyFunctor.{u, v, max u v w y} R C 1).mapIso
      ((f.inducedTensorLeftIso.{u, v, w, y} X).app V))

end Tensor

end BialgHom
