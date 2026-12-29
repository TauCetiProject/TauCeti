/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
import TauCeti.AlgebraicGeometry.LineBundle.SectionLift.Trace
import TauCeti.AlgebraicGeometry.Modules.Pullback.FlatBaseChange
import TauCeti.LinearAlgebra.Span.ScalarTower

/-!
# Base change of lifts of morphisms to global sections

Let `g : Y ⟶ X` be a morphism over a ring homomorphism `φ : R → K`, for instance the projection
from a base change of `X`, and let `P` be a lift of `g` to global sections, from a sheaf of modules
`M` on `X` to a line bundle `N` on `Y`. If endomorphisms `a` of `X` and `a'` of `Y` are compatible
with `g`, a lift of `a` to `M` and a lift of `a'` to `N` are compatible with `P` up to a scalar in
`K`, provided that every global function on `Y` comes from `K`. The scalars cancel in commutators:
if two lifts `Φ` and `Ψ` on `X` commute on a section `s` up to the scalar `c`, the corresponding
lifts on `Y` commute on `P s` up to `φ c`. For a quasi-coherent sheaf on a quasi-compact and
quasi-separated scheme, a lift along flat base change preserves spanning by a family of global
sections.

## Main results

* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.apply_apply_eq_smul_apply_apply`: commutators of
  lifts are compatible with `φ`.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.span_range_comp_eq_top_of_isPullback`: flat base
  change preserves spanning by a given family.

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

section Commutators

variable {R K : Type u} [CommRing R] [CommRing K] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of K))] {φ : R →+* K} {g : Y ⟶ X} {M : X.Modules} {N : Y.Modules}
  {P : Γ(M, ⊤) → Γ(N, ⊤)} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y N]

/-- **Commutators of lifts are compatible with base change.** Let `g : Y ⟶ X` be a morphism over a
ring homomorphism `φ : R → K`, where every global function on `Y` comes from `K`, and let `P` be a
lift of `g` to an invertible sheaf. Let `Φ`, `Ψ` be lifts of endomorphisms `a`, `b` of `X`, and let
`Φ'`, `Ψ'` be lifts of endomorphisms `a'`, `b'` of `Y` over `Spec K` with `a' ≫ g = g ≫ a` and
`b' ≫ g = g ≫ b`. If `Φ (Ψ s) = c • Ψ (Φ s)` for a section `s` and `c : R`, then
`Φ' (Ψ' (P s)) = φ c • Ψ' (Φ' (P s))`. -/
theorem apply_apply_eq_smul_apply_apply
    (hK : Function.Surjective (baseRingToGlobalSections K Y)) (hP : g.IsSectionLift M N P)
    (hg : g ≫ X ↘ Spec (.of R) = Y ↘ Spec (.of K) ≫ Spec.map (CommRingCat.ofHom φ))
    {a b : X ⟶ X} {a' b' : Y ⟶ Y} (ha : a' ≫ g = g ≫ a) (hb : b' ≫ g = g ≫ b)
    [a'.IsOver (Spec (.of K))] [b'.IsOver (Spec (.of K))]
    {Φ Ψ : Γ(M, ⊤) → Γ(M, ⊤)} {Φ' Ψ' : Γ(N, ⊤) → Γ(N, ⊤)}
    (hΦ : a.IsSectionLift M M Φ) (hΨ : b.IsSectionLift M M Ψ)
    (hΦ' : a'.IsSectionLift N N Φ') (hΨ' : b'.IsSectionLift N N Ψ')
    {c : R} {s : Γ(M, ⊤)} (hs : Φ (Ψ s) = c • Ψ (Φ s)) :
    Φ' (Ψ' (P s)) = φ c • Ψ' (Φ' (P s)) := by
  obtain ⟨k, hk⟩ := hP.exists_apply_eq_base_smul_of_comp_eq hK ha hΦ hΦ'
  obtain ⟨l, hl⟩ := hP.exists_apply_eq_base_smul_of_comp_eq hK hb hΨ hΨ'
  -- both sides are `k * l * φ c` times `P (Ψ (Φ s))`
  rw [hl, hΦ'.map_base_smul, hk, hs, hP.map_base_smul_of_comp_eq hg, hk, hΨ'.map_base_smul, hl]
  simp only [smul_smul]
  congr 1
  ring

end Commutators

section Spanning

variable {X X' : Scheme.{u}} {f : X' ⟶ X} {M : X.Modules} {M' : X'.Modules}
  {Φ : Γ(M, ⊤) → Γ(M', ⊤)}

open Limits Opposite in
/-- A lift along flat base change takes a spanning family of global sections of a quasi-coherent
sheaf on a quasi-compact and quasi-separated scheme to a spanning family. -/
theorem span_range_comp_eq_top_of_isPullback {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] [Module.Flat R B] [X.Over (Spec (.of R))] [X'.Over (Spec (.of B))]
    [CompactSpace X] [QuasiSeparatedSpace X] [M.IsQuasicoherent]
    (H : IsPullback f (X' ↘ Spec (.of B)) (X ↘ Spec (.of R)) (Spec.algebraMap R B))
    (hΦ : f.IsSectionLift M M' Φ) {ι : Type*} {s : ι → Γ(M, ⊤)}
    (hs : Submodule.span R (Set.range s) = ⊤) :
    Submodule.span B (Set.range (Φ ∘ s)) = ⊤ := by
  let N := (Scheme.Modules.pullback f).obj M
  let V := f ⁻¹ᵁ (⊤ : X.Opens)
  let : Algebra B Γ(X', V) := ((X'.baseRingToStructurePresheaf B).app (op V)).hom.toAlgebra
  let : Module B Γ(N, V) := Scheme.Modules.globalSectionsBaseModule B X' N
  have : IsScalarTower B Γ(X', V) Γ(N, V) := .of_algebraMap_smul fun r t ↦
    (Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul B X' N r t).symm
  have hpull : Submodule.span B (Set.range
      (fun t ↦ f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge t)) = ⊤ := by
    simp only [Scheme.Hom.pullbackSectionsLE_top]
    exact f.span_range_pullbackSections_of_isPullback M H (U := ⊤)
      isCompact_univ isQuasiSeparated_univ
  have hP : f.IsSectionLift M N (fun t ↦ f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge t) := by
    have heq : (fun t ↦ (Iso.refl N).hom.app ⊤
        (f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge t)) =
        (fun t ↦ f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge t) := by
      funext t
      rw [Iso.refl_hom, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    exact heq ▸ f.isSectionLift_of_iso (M := M) (Iso.refl N)
  have hspan : Submodule.span B (Set.range Φ) = ⊤ :=
    (hΦ.span_range_eq_top_iff (s := id) hP).2 hpull
  let L : Γ(M, ⊤) →ₛₗ[algebraMap R B] Γ(M', ⊤) :=
    { toFun := Φ
      map_add' := hΦ.map_add
      map_smul' := hΦ.map_base_smul_of_comp_eq H.w }
  have h := Submodule.span_image_span (S := B) L (Set.range s)
  rw [hs, Submodule.top_coe, Set.image_univ] at h
  change Submodule.span B (Set.range (L ∘ s)) = ⊤
  rw [Set.range_comp, ← h]
  exact hspan

end Spanning

end AlgebraicGeometry.Scheme.Hom.IsSectionLift
