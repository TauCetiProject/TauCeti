/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.TensorIdentity.Derived
import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Acyclic
import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
import TauCeti.Algebra.Coalgebra.Comodule.Induced.Fixed
import TauCeti.Algebra.Coalgebra.Comodule.Induced.Injective
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# First cohomology of induced comodules

Let `B → G` be a homomorphism of flat affine groups over a commutative ring, and let `V` be a
representation of `B`. In degree one, vanishing of cohomology passes from `V` to the induced
representation without any condition on the higher derived functors of induction: if
`H¹(B, V) = 0`, then `H¹(G, Ind V) = 0`. Over a field, the tensor identity gives the same statement
with coefficients: if `H¹(B, X ⊗ V) = 0` for a representation `X` of `G`, then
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

/-- If `0 → S₁ → S₂ → S₃ → 0` is a short exact sequence of representations of `B` with
`H¹(B, S₁) = 0`, then the map `(Ind S₂)ᴳ → (Ind S₃)ᴳ` is surjective. -/
private theorem exists_fixed_inducedMap_eq
    {S : ShortComplex (ComoduleCat.{u, w, max u v w y} R D)} (hS : S.ShortExact)
    (hV : IsZero (cohomology.{u, w, max u v w y} R D S.X₁ 1))
    (q : fixedSubcomodule R C (induced f.toCoalgHom S.X₃)) :
    ∃ t : fixedSubcomodule R C (induced f.toCoalgHom S.X₂),
      inducedMap f.toCoalgHom S.g t = (q : induced f.toCoalgHom S.X₃) := by
  -- Frobenius reciprocity identifies the map with `S₂ᴮ → S₃ᴮ`.
  obtain ⟨z, hz⟩ : ∃ z : fixedSubcomodule R D S.X₂,
      S.g (z : S.X₂) = f.fixedInducedEquiv S.X₃ q := by
    obtain ⟨z, hz⟩ :=
      (shortExact_map_fixedFunctor.{u, w, max u v y} R D S hS hV).moduleCat_surjective_g
        (f.fixedInducedEquiv S.X₃ q)
    exact ⟨z, (ComoduleCat.coe_fixedFunctor_map_hom_apply R D S.g z).symm.trans
      (congrArg Subtype.val hz)⟩
  have hq := congrArg (fun t ↦ (t.val : S.X₃ ⊗[R] C))
    ((f.fixedInducedEquiv S.X₃).symm_apply_apply q)
  -- Both sides are the tensor `S.g z ⊗ 1` in `S₃ ⊗ C`.
  refine ⟨(f.fixedInducedEquiv S.X₂).symm z, Subtype.ext
    ((coe_inducedMap_apply f.toCoalgHom S.g _).trans (Eq.trans ?_ hq))⟩
  rw [coe_fixedInducedEquiv_symm_apply, LinearMap.rTensor_tmul]
  exact (congrArg (· ⊗ₜ[R] (1 : C)) hz).trans (coe_fixedInducedEquiv_symm_apply f _).symm

/-- **Induction preserves the vanishing of first cohomology.** If `H¹(B, V) = 0` for a
representation `V` of `B`, then `H¹(G, Ind V) = 0`. No acyclicity of `V` for induction is
assumed. -/
theorem isZero_cohomology_one_induced (V : ComoduleCat.{u, w, max u v w y} R D)
    (hV : IsZero (cohomology.{u, w, max u v w y} R D V 1)) :
    IsZero (cohomology.{u, v, max u v w y} R C
      ((ComoduleCat.inducedFunctor f.toCoalgHom).obj V) 1) := by
  let := ComoduleCat.instEnoughInjectivesOfFlat.{u, w, max v y} R D
  let := CoalgHom.preservesInjectiveObjects_inducedFunctor.{u, v, w, max u w y} f.toCoalgHom
  let ind := ComoduleCat.inducedFunctor.{u, v, w, max u v w y} f.toCoalgHom
  let : PreservesLimitsOfSize.{0, 0} ind :=
    (ComoduleCat.inducedAdjunction.{u, v, w, max u w y} f.toCoalgHom).rightAdjoint_preservesLimits
  let : PreservesFiniteLimits ind := PreservesLimitsOfSize.preservesFiniteLimits ind
  -- Embed `V` in an injective `I`, with cokernel `Q`; then `Ind I` is injective.
  let S := ShortComplex.cokernelSequence (Injective.ι V)
  have hS : S.ShortExact := cokernelSequence_shortExact (Injective.ι V)
  let F := S.map ind
  have hF : F.Exact ∧ Mono F.f :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono ind).1 inferInstance S hS
  have := hF.2
  let T := ShortComplex.cokernelSequence F.f
  have hT : T.ShortExact := cokernelSequence_shortExact F.f
  have : Injective T.X₂ := inferInstanceAs (Injective (ind.obj (Injective.under V)))
  -- The cokernel of `Ind V → Ind I` embeds into `Ind Q`.
  let φ : T.X₃ ⟶ F.X₃ := cokernel.desc F.f F.g F.zero
  have hφg (a : T.X₂) : φ (T.g a) = F.g a :=
    (ComoduleCat.comp_apply R C T.g φ a).symm.trans
      (congrArg (fun h : F.X₂ ⟶ F.X₃ ↦ h a) (cokernel.π_desc F.f F.g F.zero))
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ.toLinearMap).2 fun x hx ↦ by
    obtain ⟨a, rfl⟩ := hT.comoduleCat_surjective_g x
    exact ((T.comoduleCat_exact_iff_function_exact).1 hT.exact a).2
      (((F.comoduleCat_exact_iff_function_exact).1 hF.1 a).1 ((hφg a).symm.trans hx))
  -- So a class of `H¹(G, Ind V)` comes from an invariant `y` of the cokernel, whose image in
  -- `(Ind Q)ᴳ = Qᴮ` lifts to `Iᴮ = (Ind I)ᴳ`, because `H¹(B, V) = 0`.
  have hδ := epi_δ_of_isZero.{u, v, max u w y} hT 0
    (isZero_cohomology_succ_of_injective.{u, v, max u w y} R C _ 0)
  refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun x ↦ ?_)
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 hδ x
  obtain ⟨y, rfl⟩ : ∃ y, (cohomologyZeroIso.{u, v, max u w y} R C T.X₃).inv.hom y = x :=
    ⟨_, (cohomologyZeroIso.{u, v, max u w y} R C T.X₃).hom_inv_id_apply x⟩
  refine (δ_zero_eq_zero_iff hT y).2 ?_
  obtain ⟨t, ht⟩ := f.exists_fixed_inducedMap_eq.{u, v, w, y} hS hV (Hom.fixedMap φ y)
  -- The underlying comodule of `T.X₂` is `Ind I`.
  let t : fixedSubcomodule R C T.X₂ := t
  exact ⟨t, Subtype.ext ((Hom.fixedMap_apply T.g t).trans
    (hφ ((hφg _).trans (ht.trans (Hom.fixedMap_apply φ y)))))⟩

end Ring

section Field

variable {k : Type u} [Field k] {G : Type v} [Ring G] [HopfAlgebra k G]
  {B : Type w} [CommRing B] [HopfAlgebra k B] (p : G →ₐc[k] B)

/-- **The tensor form in degree one.** If `H¹(B, X ⊗ V) = 0` for a representation `X` of `G` and a
representation `V` of `B`, then `H¹(G, X ⊗ Ind V) = 0`. -/
theorem isZero_cohomology_one_tensor_induced (X : ComoduleCat.{u, v, max u v w y} k G)
    (V : ComoduleCat.{u, w, max u v w y} k B)
    (hV : IsZero (cohomology.{u, w, max u v w y} k B ((ComoduleCat.tensorLeftFunctor
      ((ComoduleCat.corestrict p.toCoalgHom).obj X)).obj V) 1)) :
    IsZero (cohomology.{u, v, max u v w y} k G ((ComoduleCat.tensorLeftFunctor X).obj
      ((ComoduleCat.inducedFunctor p.toCoalgHom).obj V)) 1) :=
  (p.isZero_cohomology_one_induced.{u, v, w, y} _ hV).of_iso
    ((cohomologyFunctor.{u, v, max u v w y} k G 1).mapIso
      ((p.inducedTensorLeftIso.{u, v, w, y} X).app V))

end Field

end BialgHom
