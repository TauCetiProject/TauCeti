/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.LisseMonodromy.Constant
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.LisseMonodromy.Equivalence
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.LisseMonodromy.Field
public import TauCeti.Examples.AlgebraicGeometry.Sites.Etale.QuadraticLocalSystem

/-!
# Monodromy of the quadratic local system on `Spec ℝ`

At the geometric point `Spec ℂ ⟶ Spec ℝ`, the monodromy equivalence
`TauCeti.FiniteEtaleScheme.finiteLocallyConstantMonodromyEquivalence` sends the nonconstant finite
lisse sheaf `TauCeti.Examples.QuadraticLocalSystem.quadraticLocalSystem` of `ℤ/3`-modules, as a
locally constant sheaf with finite values (`TauCeti.Examples.LisseMonodromy.quadraticSheaf`), to
`ℤ/3` with complex conjugation acting by `-1`
(`TauCeti.Examples.LisseMonodromy.etaleStalkQuadraticLocalSystemEquiv_monodromyRepresentation`), and
the constant sheaf on `ℤ/3` to a trivial representation. The two representations are not isomorphic
(`TauCeti.Examples.LisseMonodromy.isEmpty_iso`), although the two stalks are isomorphic as modules:
the equivalence depends on the action.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry PreGaloisCategory Complex TauCeti.FiniteEtaleScheme
  TauCeti.Examples.QuadraticLocalSystem

namespace TauCeti.Examples.LisseMonodromy

/-- The geometric point `Spec ℂ ⟶ Spec ℝ`. -/
noncomputable abbrev complexPoint : Spec (.of ℂ) ⟶ Spec (.of ℝ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

/-- Complex conjugation, as an element of the étale fundamental group of `Spec ℝ` at `Spec ℂ`. -/
noncomputable def conjLoop : EtaleFundamentalGroup complexPoint :=
  toAutContinuousMulEquiv (fiber complexPoint) Gal(ℂ/ℝ) conjAe

/-- The quadratic local system, as a locally constant sheaf with finite values. -/
noncomputable abbrev quadraticSheaf : FiniteLocallyConstantModuleSheaf (Spec (.of ℝ)) (ZMod 3) :=
  ⟨quadraticLocalSystem,
    Sheaf.isLocallyConstantIn_finite_iff_isFiniteLisse.2 isFiniteLisse_quadraticLocalSystem⟩

/-- Complex conjugation acts by `-1` on the stalk at `Spec ℂ` of the quadratic local system. -/
theorem monodromyRepresentation_quadraticSheaf_conjLoop
    (a : (TauCeti.AlgebraicGeometry.Scheme.etaleStalk (ZMod 3) complexPoint).obj
      quadraticSheaf.obj) :
    monodromyRepresentation complexPoint quadraticSheaf conjLoop a = -a :=
  (monodromyRepresentation_toAutContinuousMulEquiv ℝ ℂ quadraticSheaf conjAe a).trans
    (galoisStalkMap_conjAe_quadraticLocalSystem a)

/-- **The monodromy of the quadratic local system.** Under the identification of the stalk of the
quadratic local system with `ℤ/3`, complex conjugation acts on `ℤ/3` by `-1`. -/
theorem etaleStalkQuadraticLocalSystemEquiv_monodromyRepresentation
    (a : (TauCeti.AlgebraicGeometry.Scheme.etaleStalk (ZMod 3) complexPoint).obj
      quadraticSheaf.obj) :
    etaleStalkQuadraticLocalSystemEquiv
        (monodromyRepresentation complexPoint quadraticSheaf conjLoop a) =
      -etaleStalkQuadraticLocalSystemEquiv a :=
  (congrArg _ (monodromyRepresentation_quadraticSheaf_conjLoop a)).trans (map_neg _ _)

/-- **The monodromy equivalence tells the quadratic local system from the constant sheaf.** Complex
conjugation acts by `-1` on the monodromy representation of the first and trivially on that of the
second, so the two representations are not isomorphic. -/
theorem isEmpty_iso :
    IsEmpty ((finiteLocallyConstantMonodromyEquivalence (ZMod 3) complexPoint).functor.obj
        quadraticSheaf ≅
      (finiteLocallyConstantMonodromyEquivalence (ZMod 3) complexPoint).functor.obj
        (constantModuleSheaf (Spec (.of ℝ)) (ModuleCat.of (ZMod 3) (ZMod 3)))) := by
  refine ⟨fun e ↦ ?_⟩
  let φ : quadraticSheaf ≅ constantModuleSheaf (Spec (.of ℝ)) (ModuleCat.of (ZMod 3) (ZMod 3)) :=
    (finiteLocallyConstantMonodromyEquivalence (ZMod 3) complexPoint).functor.preimageIso e
  let ψ := (AlgebraicGeometry.Scheme.etaleStalk (ZMod 3) complexPoint).mapIso
    ((ObjectProperty.ι _).mapIso φ)
  -- A nonzero element `a` of the stalk of the quadratic local system would satisfy `-a = a`.
  let a := etaleStalkQuadraticLocalSystemEquiv.symm 1
  have h := etaleStalk_map_monodromyRepresentation φ.hom conjLoop a
  rw [monodromyRepresentation_constantModuleSheaf,
    monodromyRepresentation_quadraticSheaf_conjLoop] at h
  have h' : -a = a := ψ.toLinearEquiv.injective h
  have h₁ := congrArg etaleStalkQuadraticLocalSystemEquiv h'
  rw [map_neg, LinearEquiv.apply_symm_apply] at h₁
  exact absurd h₁ (by decide)

end TauCeti.Examples.LisseMonodromy
