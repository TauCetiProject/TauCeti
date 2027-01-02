/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
import TauCeti.CategoryTheory.Abelian.Exact

/-!
# Right exact functors and quasi-isomorphisms in the top degrees

Let `F` be a right exact functor between abelian categories and `u : K ⟶ L` a quasi-isomorphism of
cochain complexes which vanish in degrees `> n`. Applying `F` termwise need not give a
quasi-isomorphism, but it does so in degree `n`
(`CochainComplex.quasiIsoAt_mapHomologicalComplex_map_of_isStrictlyLE`). It also does so in degree
`n - 1` if `F` keeps the first map of every short exact sequence with last term `Lⁿ` injective
(`CochainComplex.quasiIsoAt_mapHomologicalComplex_map_of_mono`), for instance if `F` is a tensor
product and `Lⁿ` is flat. Both are seen on the mapping cone `N` of `u`, which is acyclic: `F` keeps
`N` exact in degree `i` as soon as it keeps the inclusion of the cycles `Zⁱ⁺¹ ⟶ Nⁱ⁺¹` injective
(`CochainComplex.exactAt_mapHomologicalComplex_obj`).

In degree `n - 1` the extra condition is needed: for `F = - ⊗ ℤ/2` on abelian groups and the
quasi-isomorphism from `ℤ ⟶ ℤ`, multiplication by `2`, in degrees `-1` and `0`, to `ℤ/2` in degree
`0`, the image of the first complex has homology `ℤ/2` in degree `-1`.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  (F : C ⥤ D) [PreservesFiniteColimits F] [F.Additive]

/-- Let `N` be a complex which is exact in degrees `n` and `m = n + 1`. A right exact functor which
keeps the inclusion of the cycles in degree `m` injective keeps `N` exact in degree `n`. -/
theorem exactAt_mapHomologicalComplex_obj {N : CochainComplex C ℤ} {n m : ℤ} (hnm : n + 1 = m)
    (hn : N.ExactAt n) (hm : N.ExactAt m) [Mono (F.map (N.iCycles m))] :
    ((F.mapHomologicalComplex (.up ℤ)).obj N).ExactAt n := by
  rw [exactAt_iff' _ (n - 1) n m (by simp) (by simp [hnm])] at hn ⊢
  have := epi_toCycles_of_exactAt hm (i := n) (by simp [← hnm])
  -- `Nⁿ⁻¹ ⟶ Nⁿ ⟶ Zᵐ ⟶ 0` is exact, and `F` keeps it exact
  let T := ShortComplex.mk (N.d (n - 1) n) (N.toCycles n m) (by simp)
  let ψ : T ⟶ N.sc' (n - 1) n m := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := N.iCycles m }
  have hT : T.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2 hn
  let ψ' : T.map F ⟶ ((F.mapHomologicalComplex (.up ℤ)).obj N).sc' (n - 1) n m :=
    F.mapShortComplex.map ψ
  have : Epi ψ'.τ₁ := inferInstanceAs (Epi (F.map (𝟙 _)))
  have : IsIso ψ'.τ₂ := inferInstanceAs (IsIso (F.map (𝟙 _)))
  have : Mono ψ'.τ₃ := inferInstanceAs (Mono (F.map (N.iCycles m)))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ').1
    (hT.map_of_epi_of_preservesCokernel F ‹_› inferInstance)

variable {K L : CochainComplex C ℤ} (u : K ⟶ L) [QuasiIso u] {n m : ℤ}

/-- A right exact functor `F` takes a quasi-isomorphism `u` to a quasi-isomorphism in degree `m` if
it keeps the inclusions of the cycles of the mapping cone of `u` in degrees `m` and `m + 1`
injective. -/
private lemma quasiIsoAt_map_of_mono_map_iCycles (hm : Mono (F.map ((mappingCone u).iCycles m)))
    (hm' : Mono (F.map ((mappingCone u).iCycles (m + 1)))) :
    QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map u) m := by
  have hN := (quasiIso_iff_acyclic_mappingCone u).1 inferInstance
  have h {i j : ℤ} (hij : i + 1 = j) (_ : Mono (F.map ((mappingCone u).iCycles j))) :
      (mappingCone ((F.mapHomologicalComplex (.up ℤ)).map u)).ExactAt i :=
    (exactAt_mapHomologicalComplex_obj F hij (hN i) (hN j)).of_iso
      (mappingCone.mapHomologicalComplexIso u F)
  have h₁ := ((exactAt_mappingCone_iff _ _).1 (h (sub_add_cancel m 1) hm)).2
  have h₂ := ((exactAt_mappingCone_iff _ _).1 (h rfl hm')).1
  rw [sub_add_cancel] at h₁
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_of_mono_of_epi _

/-- In degrees `≥ n`, all elements of a complex which vanishes in degrees `> n` are cycles. -/
private lemma isIso_iCycles_of_isStrictlyLE (N : CochainComplex C ℤ) [N.IsStrictlyLE n]
    (hm : n ≤ m) : IsIso (N.iCycles m) :=
  N.isIso_iCycles m (m + 1) (by simp) ((N.isZero_of_isStrictlyLE n (m + 1)).eq_of_tgt _ _)

variable (n) in
/-- A right exact functor takes a quasi-isomorphism between complexes which vanish in degrees `> n`
to a quasi-isomorphism in degree `n`. -/
theorem quasiIsoAt_mapHomologicalComplex_map_of_isStrictlyLE [K.IsStrictlyLE n]
    [L.IsStrictlyLE n] : QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map u) n := by
  have := isStrictlyLE_mappingCone u n n n
  have := isIso_iCycles_of_isStrictlyLE (mappingCone u) (le_refl n)
  have := isIso_iCycles_of_isStrictlyLE (mappingCone u) (show n ≤ n + 1 by lia)
  exact quasiIsoAt_map_of_mono_map_iCycles F u inferInstance inferInstance

/-- Let `u : K ⟶ L` be a quasi-isomorphism between complexes which vanish in degrees `> m`, where
`m = n + 1`. If a right exact functor `F` keeps the first map of every short exact sequence with
last term `L.X m` injective, then it takes `u` to a quasi-isomorphism in degree `n`. -/
theorem quasiIsoAt_mapHomologicalComplex_map_of_mono (hnm : n + 1 = m) [K.IsStrictlyLE m]
    [L.IsStrictlyLE m]
    (hF : ∀ ⦃A B : C⦄ (i : A ⟶ B) (p : B ⟶ L.X m) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact → Mono (F.map i)) :
    QuasiIsoAt ((F.mapHomologicalComplex (.up ℤ)).map u) n := by
  let N := mappingCone u
  have : N.IsStrictlyLE m := isStrictlyLE_mappingCone u m m m
  have hN : N.ExactAt m := (quasiIso_iff_acyclic_mappingCone u).1 inferInstance m
  have := N.isIso_iCycles_of_isStrictlyLE (le_refl m)
  -- in degree `m` the mapping cone `N` is `L`, and `Zⁿ ⟶ Nⁿ ⟶ Nᵐ` is short exact
  have : IsIso ((mappingCone.inr u).f m) :=
    mappingCone.isIso_inr_f_of_isZero u m (K.isZero_of_isStrictlyLE m (m + 1))
  have := epi_toCycles_of_exactAt hN (i := n) (by simp [← hnm])
  have : Epi (N.d n m) := N.toCycles_i n m ▸ epi_comp _ _
  let S := ShortComplex.mk (N.iCycles n) (N.d n m) (by simp)
  have hS : S.ShortExact :=
    .mk' (ShortComplex.exact_of_f_is_kernel _ (N.cyclesIsKernel n m (by simp [hnm])))
      inferInstance this
  refine quasiIsoAt_map_of_mono_map_iCycles F u ?_ (hnm ▸ inferInstanceAs (Mono (F.map _)))
  exact hF (N.iCycles n) (N.d n m ≫ inv ((mappingCone.inr u).f m)) (by simp)
    (ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := S) (Iso.refl _) (Iso.refl _)
      (asIso ((mappingCone.inr u).f m)).symm) hS)

end CochainComplex
