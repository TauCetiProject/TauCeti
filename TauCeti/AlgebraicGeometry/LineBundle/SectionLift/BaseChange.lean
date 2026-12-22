/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange

/-!
# Base change of lifts of morphisms to global sections

Let `g : Y ⟶ X` be a morphism over a ring homomorphism `φ : R → K`, for instance the projection
from a base change of `X`, and let `P` be a lift of `g` to global sections, from a sheaf of modules
`M` on `X` to a line bundle `N` on `Y`. If endomorphisms `a` of `X` and `a'` of `Y` are compatible
with `g`, a lift of `a` to `M` and a lift of `a'` to `N` are compatible with `P` up to a scalar in
`K`, provided that every global function on `Y` comes from `K`. The scalars cancel in commutators:
if two lifts `Φ` and `Ψ` on `X` commute on a section `s` up to the scalar `c`, the corresponding
lifts on `Y` commute on `P s` up to `φ c`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.map_base_smul_of_comp_eq`: a lift of a morphism over
  `φ : R → K` is semilinear over `φ`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_apply_eq_base_smul_of_comp_eq`: the lifts of
  two endomorphisms compatible with `g` are compatible with a lift of `g` up to a scalar.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.apply_apply_eq_map_smul`: commutators of lifts are
  compatible with `φ`.

## References

* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966), §1, for
  the action of the theta group of a line bundle on sections.
* Adapted from `New.ThetaObject.IsPullbackAlong.translationLift_comm_coordSection` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  stated there for translations and the coordinate sections of an object of a theta family.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.IsSectionLift

open Scheme.Modules

variable {R K : Type u} [CommRing R] [CommRing K] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of K))] {φ : R →+* K} {g : Y ⟶ X} {M : X.Modules} {N : Y.Modules}
  {P : Γ(M, ⊤) → Γ(N, ⊤)}

/-- A lift of a morphism `g : Y ⟶ X` over a ring homomorphism `φ : R → K` is semilinear over
`φ`. -/
theorem map_base_smul_of_comp_eq (hP : g.IsSectionLift M N P)
    (hg : g ≫ X ↘ Spec (.of R) = Y ↘ Spec (.of K) ≫ Spec.map (CommRingCat.ofHom φ))
    (r : R) (s : Γ(M, ⊤)) : P (r • s) = φ r • P s := by
  -- `g` carries the function given by `r : R` to the function given by `φ r`
  have h := congrArg (fun ψ ↦ ψ.hom r)
    (TauCeti.AlgebraicGeometry.baseRingToStructurePresheaf_app_comp_appLE hg
      (W := ⊤) (W' := ⊤) le_top)
  simp only [Scheme.baseRingToStructurePresheaf_app_top, CommRingCat.comp_apply,
    CommRingCat.hom_ofHom] at h
  rw [base_smul_globalSections, hP.map_smul, base_smul_globalSections, Scheme.Hom.appTop,
    Scheme.Hom.app_eq_appLE]
  exact congrArg (· • P s) h

variable [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y N]

/-- Let `P` be a lift of `g : Y ⟶ X` to an invertible sheaf on a scheme `Y` over `K` all of whose
global functions come from `K`. If `a' ≫ g = g ≫ a` for endomorphisms `a` of `X` and `a'` of `Y`,
then lifts `Φ` of `a` and `Φ'` of `a'` are compatible with `P` up to a scalar:
`Φ' (P s) = k • P (Φ s)` for one `k : K`. -/
theorem exists_apply_eq_base_smul_of_comp_eq
    (hK : Function.Surjective (baseRingToGlobalSections K Y)) (hP : g.IsSectionLift M N P)
    {a : X ⟶ X} {a' : Y ⟶ Y} (ha : a' ≫ g = g ≫ a) {Φ : Γ(M, ⊤) → Γ(M, ⊤)}
    {Φ' : Γ(N, ⊤) → Γ(N, ⊤)} (hΦ : a.IsSectionLift M M Φ) (hΦ' : a'.IsSectionLift N N Φ') :
    ∃ k : K, ∀ s, Φ' (P s) = k • P (Φ s) := by
  have h := hP.comp hΦ'
  rw [ha] at h
  exact (hΦ.comp hP).exists_eq_base_smul hK h

/-- **Commutators of lifts are compatible with base change.** Let `g : Y ⟶ X` be a morphism over a
ring homomorphism `φ : R → K`, where every global function on `Y` comes from `K`, and let `P` be a
lift of `g` to an invertible sheaf. Let `Φ`, `Ψ` be lifts of endomorphisms `a`, `b` of `X`, and let
`Φ'`, `Ψ'` be `K`-linear lifts of endomorphisms `a'`, `b'` of `Y` with `a' ≫ g = g ≫ a` and
`b' ≫ g = g ≫ b`. If `Φ (Ψ s) = c • Ψ (Φ s)` for a section `s` and `c : R`, then
`Φ' (Ψ' (P s)) = φ c • Ψ' (Φ' (P s))`. -/
theorem apply_apply_eq_map_smul
    (hK : Function.Surjective (baseRingToGlobalSections K Y)) (hP : g.IsSectionLift M N P)
    (hg : g ≫ X ↘ Spec (.of R) = Y ↘ Spec (.of K) ≫ Spec.map (CommRingCat.ofHom φ))
    {a b : X ⟶ X} {a' b' : Y ⟶ Y} (ha : a' ≫ g = g ≫ a) (hb : b' ≫ g = g ≫ b)
    {Φ Ψ : Γ(M, ⊤) → Γ(M, ⊤)} {Φ' Ψ' : Module.End K Γ(N, ⊤)}
    (hΦ : a.IsSectionLift M M Φ) (hΨ : b.IsSectionLift M M Ψ)
    (hΦ' : a'.IsSectionLift N N Φ') (hΨ' : b'.IsSectionLift N N Ψ')
    {c : R} {s : Γ(M, ⊤)} (hs : Φ (Ψ s) = c • Ψ (Φ s)) :
    Φ' (Ψ' (P s)) = φ c • Ψ' (Φ' (P s)) := by
  obtain ⟨k, hk⟩ := hP.exists_apply_eq_base_smul_of_comp_eq hK ha hΦ hΦ'
  obtain ⟨l, hl⟩ := hP.exists_apply_eq_base_smul_of_comp_eq hK hb hΨ hΨ'
  -- both sides are `k * l * φ c` times `P (Ψ (Φ s))`
  rw [hl, _root_.map_smul, hk, hs, hP.map_base_smul_of_comp_eq hg, hk, _root_.map_smul, hl]
  simp only [smul_smul]
  congr 1
  ring

end AlgebraicGeometry.Scheme.Hom.IsSectionLift
