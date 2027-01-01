/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Modification
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Orbit

/-!
# Regularizing a difference connection along finite orbit segments

A change of bundle supported on a set `t` regularizes the connection on a set `s`
when the new connection identifies its source and target lattices at each point of `s`.
The forward case takes `t = s`; the inverse case takes `t = σ.hom '' s` (or `{σ.hom b}`
for a singleton). In the original generic fiber this amounts to transporting the
prescribed lattices by the semilinear Frobenius or its preimage.

On an arbitrary integral scheme, uniqueness holds whenever the modification support `t`
lies in `s` and every nonempty subset of `t` has a forward exit, or (for inverse
regularizations) when `t ⊆ σ.hom '' s` and every nonempty subset of `t` has a backward
exit. On a Noetherian integral curve, finite sets satisfying the corresponding exit
condition admit forward and inverse regularizations; for modifications whose support `t`
lies in the regularized set `s` (for example, forward regularizations), the rational
comparison between two models also extends uniquely whenever every periodic orbit leaves
`t` (whereas the inverse case uses the backward-exit criterion above).
-/

public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}

variable {A B C : RationalDifferenceConnection σ}
    (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B)

/-- A rational horizontal isomorphism which leaves the lattices outside `t`
unchanged and makes the target connection regular and invertible on `s`.
Forward regularization takes `t = s`; inverse regularization takes `t = σ.hom '' s`. -/
def RegularizesOn (s t : Set X) : Prop :=
  (∀ x ∉ t, modifiedLattice (WithRationalHom.fiberIso e) x = A.bundle.localLattice x) ∧
  ∀ x ∈ s, modifiedLattice B.connectionIso x = B.bundle.localLattice x

/-- A change regularizes on `s` with support in `t` exactly when it preserves the lattices
off `t` and the new connection identifies the local lattices with their pullbacks on `s`. -/
theorem regularizesOn_def (s t : Set X) :
    RegularizesOn e s t ↔
      (∀ x ∉ t, modifiedLattice (WithRationalHom.fiberIso e) x = A.bundle.localLattice x) ∧
      ∀ x ∈ s, modifiedLattice B.connectionIso x = B.bundle.localLattice x :=
  Iff.rfl

variable {e} {s t : Set X}

/-- Off the modification support `t`, a regularization preserves the source local lattice. -/
theorem RegularizesOn.modifiedLattice_eq_localLattice_of_notMem (he : RegularizesOn e s t)
    {x : X} (hx : x ∉ t) :
    modifiedLattice (WithRationalHom.fiberIso e) x = A.bundle.localLattice x :=
  he.1 x hx

/-- On the regularized set `s`, the target connection identifies its local lattice with
the inverse image of the pullback lattice. -/
theorem RegularizesOn.modifiedLattice_connectionIso_eq_of_mem (he : RegularizesOn e s t)
    {x : X} (hx : x ∈ s) :
    modifiedLattice B.connectionIso x = B.bundle.localLattice x :=
  he.2 x hx

/-- `RegularizesOn` is antitone in the regularized set `s` and monotone in the
modification support `t`. -/
theorem RegularizesOn.mono (he : RegularizesOn e s t) {s' t' : Set X}
    (hs : s' ⊆ s) (ht : t ⊆ t') : RegularizesOn e s' t' :=
  ⟨fun x hx ↦ he.1 x fun h ↦ hx (ht h), fun x hx ↦ he.2 x (hs hx)⟩

/-- The identity regularizes exactly the sets where the connection is already regular
and invertible. -/
@[simp] theorem regularizesOn_refl_iff :
    RegularizesOn (Iso.refl ((toWithRationalHom σ).obj A)) s t ↔
      ∀ x ∈ s, modifiedLattice A.connectionIso x = A.bundle.localLattice x := by
  simp only [regularizesOn_def, WithRationalHom.fiberIso_refl, modifiedLattice_refl,
    implies_true, true_and]

/-- Inverting a regularization supported on `t` preserves the support `t` and regularizes
any set where the source connection was already regular and invertible. -/
theorem RegularizesOn.symm (he : RegularizesOn e s t) {u : Set X}
    (hreg : ∀ x ∈ u, modifiedLattice A.connectionIso x = A.bundle.localLattice x) :
    RegularizesOn e.symm u t := by
  refine ⟨fun x hx ↦ ?_, hreg⟩
  rw [WithRationalHom.fiberIso_symm, modifiedLattice_symm_eq_iff]
  exact he.1 x hx

/-- Regularity with regular inverse is unchanged if neither the point nor its successor
belongs to the support of the regularization. -/
theorem RegularizesOn.modifiedLattice_connectionIso_eq_iff_of_notMem
    (he : RegularizesOn e s t) {x : X} (hx : x ∉ t) (hn : σ.hom x ∉ t) :
    modifiedLattice B.connectionIso x = B.bundle.localLattice x ↔
      modifiedLattice A.connectionIso x = A.bundle.localLattice x := by
  rw [modifiedLattice_connectionIso_eq_iff e, he.1 _ hn, he.1 _ hx,
    image_frobenius_localLattice, SetLike.coe_set_eq]

/-- A subsequent change preserves the first regularization if it leaves both each point
still relying on that regularization and its successor unchanged. -/
theorem RegularizesOn.trans {f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C}
    {s₁ t₁ s₂ t₂ : Set X} (he : RegularizesOn e s₁ t₁) (hf : RegularizesOn f s₂ t₂)
    (h : ∀ x ∈ s₁, x ∉ s₂ → x ∉ t₂ ∧ σ.hom x ∉ t₂) :
    RegularizesOn (e ≪≫ f) (s₁ ∪ s₂) (t₁ ∪ t₂) := by
  constructor
  · intro x hx
    rw [WithRationalHom.fiberIso_trans, modifiedLattice_trans,
      hf.1 x (fun ht₂ ↦ hx (.inr ht₂)), ← modifiedLattice_def, he.1 x (fun ht₁ ↦ hx (.inl ht₁))]
  intro x hx
  by_cases hs₂ : x ∈ s₂
  · exact hf.2 x hs₂
  have hs₁ := hx.resolve_right hs₂
  obtain ⟨ht₂, hnt₂⟩ := h x hs₁ hs₂
  exact (hf.modifiedLattice_connectionIso_eq_iff_of_notMem ht₂ hnt₂).mpr (he.2 x hs₁)

/-- If the successor is outside the support of the modification, the only
possible lattice at a point of regularization is the inverse image under the
original connection of the local lattice of the pullback. -/
theorem RegularizesOn.modifiedLattice_eq_of_notMem
    (he : RegularizesOn e s t) {x : X} (hx : x ∈ s) (hn : σ.hom x ∉ t) :
    modifiedLattice (WithRationalHom.fiberIso e) x = modifiedLattice A.connectionIso x := by
  have h := (modifiedLattice_connectionIso_eq_iff e x).mp (he.2 x hx)
  rw [he.1 _ hn, image_frobenius_localLattice] at h
  exact SetLike.coe_injective h.symm

/-- At a regularized point outside the modification support, the modified successor lattice
is the Frobenius preimage of the original lattice. -/
theorem RegularizesOn.modifiedLattice_apply_eq_comap_of_notMem
    (he : RegularizesOn e s t) {x : X} (hx : x ∈ s) (hxt : x ∉ t) :
    modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x) =
      (A.bundle.localLattice x).comap (A.frobeniusStalk x) := by
  rw [← he.1 x hxt]
  exact (modifiedLattice_connectionIso_eq_iff_eq_comap e x).mp (he.2 x hx)

/-- Frobenius carries the modified successor lattice onto the unchanged lattice at a
regularized point outside the modification support. -/
theorem RegularizesOn.map_modifiedLattice_apply_of_notMem
    (he : RegularizesOn e s t) {x : X} (hx : x ∈ s) (hxt : x ∉ t) :
    (modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x)).map (A.frobeniusStalk x) =
      A.bundle.localLattice x := by
  rw [he.modifiedLattice_apply_eq_comap_of_notMem hx hxt,
    Submodule.map_comap_eq_of_surjective (A.frobeniusStalk_bijective x).surjective]

/-- Membership in the modified successor lattice at a regularized point outside the
modification support is tested by Frobenius at that point. -/
theorem RegularizesOn.mem_modifiedLattice_apply_iff_of_notMem
    (he : RegularizesOn e s t) {x : X} (hx : x ∈ s) (hxt : x ∉ t)
    (v : ((genericFiber X).obj A.bundle).obj) :
    v ∈ modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x) ↔
      A.toFrobeniusModule.obj.frobenius v ∈ A.bundle.localLattice x := by
  rw [he.modifiedLattice_apply_eq_comap_of_notMem hx hxt, Submodule.mem_comap, coe_frobeniusStalk]

/-- When the regularized set is disjoint from the modification support, the Frobenius
preimages on the successors and the original lattices off `t` characterize regularization. -/
theorem regularizesOn_iff_of_disjoint (hdisj : Disjoint s t) :
    RegularizesOn e s t ↔
      (∀ x ∉ t, modifiedLattice (WithRationalHom.fiberIso e) x = A.bundle.localLattice x) ∧
      ∀ x ∈ s, modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x) =
        (A.bundle.localLattice x).comap (A.frobeniusStalk x) := by
  rw [regularizesOn_def]
  refine and_congr_right fun hoff ↦ forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_
  rw [modifiedLattice_connectionIso_eq_iff_eq_comap e,
    hoff x (Set.disjoint_left.mp hdisj hx)]

/-- The rational comparison of two regularizations with support `t ⊆ s` extends uniquely
to a regular horizontal isomorphism if each periodic orbit leaves `t`. The support may
contain entire infinite orbits. -/
theorem RegularizesOn.existsUnique_mapIso [NoetherianSpace X]
    {f : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj C}
    (he : RegularizesOn e s t) (hf : RegularizesOn f s t) (hts : t ⊆ s)
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    (hexit : ∀ p ∈ Function.periodicPts (CodimensionOnePoint.isoCongr σ),
      ∃ n : ℕ, ((CodimensionOnePoint.isoCongr σ)^[n] p : X) ∉ t) :
    ∃! φ : B ≅ C, (toWithRationalHom σ).mapIso φ = e.symm ≪≫ f := by
  let S := {p : CodimensionOnePoint X | (p : X) ∉ t}
  apply (existsUnique_toWithRationalHom_mapIso_eq_iff_forall_mem (S := S)
    hexit hX (e.symm ≪≫ f) ?_ ?_).mpr
  · intro p hp
    rw [← WithRationalHom.fiberIso_hom, WithRationalHom.fiberIso_trans,
      WithRationalHom.fiberIso_symm]
    exact (map_localLattice_eq_iff_modifiedLattice_eq
      (WithRationalHom.fiberIso e) (WithRationalHom.fiberIso f) p).mpr
      ((he.1 p hp).trans (hf.1 p hp).symm)
  · intro p hp
    rw [image_frobenius_localLattice, he.2 p (hts (not_not.mp hp))]
  · intro p hp
    rw [image_frobenius_localLattice, hf.2 p (hts (not_not.mp hp))]

/-- If the support `t` is contained in `s` and every nonempty subset of `t` has a point
whose successor leaves it, the regularization is unique over the source on any integral scheme. -/
theorem RegularizesOn.existsUnique_mapIso_of_subset
    {f : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj C}
    (he : RegularizesOn e s t) (hf : RegularizesOn f s t) (hts : t ⊆ s)
    (hexit : ∀ u ⊆ t, u.Nonempty → ∃ x ∈ u, σ.hom x ∉ u) :
    ∃! φ : B ≅ C, (toWithRationalHom σ).mapIso φ = e.symm ≪≫ f := by
  let D : Set X := {x | modifiedLattice (WithRationalHom.fiberIso e) x ≠
    modifiedLattice (WithRationalHom.fiberIso f) x}
  have hDt : D ⊆ t := fun x hx ↦ by_contra fun ht ↦
    hx ((he.1 x ht).trans (hf.1 x ht).symm)
  have hDempty : D = ∅ := by
    by_contra hne
    obtain ⟨x, hx, hnx⟩ := hexit D hDt (Set.ne_empty_iff_nonempty.mp hne)
    have hsucc : modifiedLattice (WithRationalHom.fiberIso e) (σ.hom x) =
        modifiedLattice (WithRationalHom.fiberIso f) (σ.hom x) := not_not.mp hnx
    have he1 := (modifiedLattice_connectionIso_eq_iff e x).mp (he.2 x (hts (hDt hx)))
    have hf1 := (modifiedLattice_connectionIso_eq_iff f x).mp (hf.2 x (hts (hDt hx)))
    exact hx (SetLike.coe_injective (he1.symm.trans (hsucc ▸ hf1)))
  refine (Iso.existsUnique_toWithRationalHom_mapIso_eq_iff_forall_modifiedLattice_eq e f).mpr
    fun x ↦ not_not.mp fun hx ↦ ?_
  have : x ∈ D := hx
  rw [hDempty] at this
  exact this

/-- If the support `t` is contained in `σ.hom '' s` and every nonempty subset of `t` has a point
whose predecessor leaves it, the regularization is unique over the source on any integral scheme. -/
theorem RegularizesOn.existsUnique_mapIso_of_subset_image_hom
    {f : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj C}
    (he : RegularizesOn e s t) (hf : RegularizesOn f s t) (hts : t ⊆ σ.hom '' s)
    (hexit : ∀ u ⊆ t, u.Nonempty → ∃ x ∈ u, σ.inv x ∉ u) :
    ∃! φ : B ≅ C, (toWithRationalHom σ).mapIso φ = e.symm ≪≫ f := by
  let D : Set X := {x | modifiedLattice (WithRationalHom.fiberIso e) x ≠
    modifiedLattice (WithRationalHom.fiberIso f) x}
  have hDt : D ⊆ t := fun x hx ↦ by_contra fun ht ↦
    hx ((he.1 x ht).trans (hf.1 x ht).symm)
  have hDempty : D = ∅ := by
    by_contra hne
    obtain ⟨x, hx, hpx⟩ := hexit D hDt (Set.ne_empty_iff_nonempty.mp hne)
    obtain ⟨y, hy, rfl⟩ := hts (hDt hx)
    have hpred : modifiedLattice (WithRationalHom.fiberIso e) y =
        modifiedLattice (WithRationalHom.fiberIso f) y :=
      not_not.mp (by rwa [Scheme.hom_inv_apply] at hpx)
    have he1 := (modifiedLattice_connectionIso_eq_iff_eq_comap e y).mp (he.2 y hy)
    have hf1 := (modifiedLattice_connectionIso_eq_iff_eq_comap f y).mp (hf.2 y hy)
    exact hx (he1.trans (hpred ▸ hf1.symm))
  refine (Iso.existsUnique_toWithRationalHom_mapIso_eq_iff_forall_modifiedLattice_eq e f).mpr
    fun x ↦ not_not.mp fun hx ↦ ?_
  have : x ∈ D := hx
  rw [hDempty] at this
  exact this

section Existence

variable [NoetherianSpace X]

/-- On a Noetherian integral scheme of dimension at most one, a rational difference connection
can be regularized at any nonfixed point by changing only the lattice there. -/
theorem exists_regularizesOn_singleton (A : RationalDifferenceConnection σ)
    (hX : topologicalKrullDim X ≤ 1) (a : X) (ha : σ.hom a ≠ a) :
    ∃ (B : RationalDifferenceConnection σ)
      (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      RegularizesOn e {a} {a} := by
  obtain ⟨B, e, hon, hoff⟩ :=
    A.exists_modifiedLattice_eq_of_isFullLattice hX a (modifiedLattice A.connectionIso a)
  refine ⟨B, e, fun x hx ↦ hoff x hx, ?_⟩
  rintro x (rfl : x = a)
  rw [modifiedLattice_connectionIso_eq_iff e, hoff _ ha, hon]
  exact A.image_frobenius_localLattice x

/-- On a Noetherian integral scheme of dimension at most one, any finite set whose every
nonempty subset has a forward exit can be regularized by changing lattices only on that set. -/
theorem exists_regularizesOn (A : RationalDifferenceConnection σ)
    (hX : topologicalKrullDim X ≤ 1) (s : Set X) (hs : s.Finite)
    (hexit : ∀ u ⊆ s, u.Nonempty → ∃ x ∈ u, σ.hom x ∉ u) :
    ∃ (B : RationalDifferenceConnection σ)
      (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      RegularizesOn e s s := by
  by_cases hn : s.Nonempty
  · obtain ⟨x, hx, hout⟩ := hexit s (Set.Subset.refl s) hn
    obtain ⟨B, e, he⟩ := A.exists_regularizesOn_singleton hX x
      (fun h ↦ hout (h.symm ▸ hx))
    obtain ⟨C, f, hf⟩ := exists_regularizesOn B hX (s \ {x}) hs.sdiff
      (fun u hu ↦ hexit u (hu.trans Set.sdiff_subset))
    have h := he.trans hf (by
      rintro y (rfl : y = x) hy
      exact ⟨hy, fun hmem ↦ hout hmem.1⟩)
    rw [Set.singleton_union, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] at h
    exact ⟨C, e ≪≫ f, h⟩
  exact ⟨A, Iso.refl _, regularizesOn_refl_iff.mpr fun x hx ↦ (hn ⟨x, hx⟩).elim⟩
termination_by s.ncard
decreasing_by exact Set.ncard_sdiff_singleton_lt_of_mem hx hs

/-- On a Noetherian integral scheme of dimension at most one, any nonfixed `b` admits an
inverse modification at `σ b`. -/
theorem exists_regularizesOn_singleton_hom (A : RationalDifferenceConnection σ)
    (hX : topologicalKrullDim X ≤ 1) (b : X) (hb : σ.hom b ≠ b) :
    ∃ (B : RationalDifferenceConnection σ)
      (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      RegularizesOn e {b} {σ.hom b} := by
  obtain ⟨B, e, hon, hoff⟩ := A.exists_modifiedLattice_eq_of_isFullLattice hX (σ.hom b)
    ((A.bundle.localLattice b).comap (A.frobeniusStalk b))
  refine ⟨B, e, (regularizesOn_iff_of_disjoint (Set.disjoint_singleton.mpr (Ne.symm hb))).mpr ?_⟩
  simpa only [Set.mem_singleton_iff, forall_eq] using And.intro hoff hon

/-- On a Noetherian integral scheme of dimension at most one, any finite set whose every
nonempty subset has a backward exit can be inversely regularized by changing lattices only on
`σ.hom '' s`. -/
theorem exists_regularizesOn_image_hom (A : RationalDifferenceConnection σ)
    (hX : topologicalKrullDim X ≤ 1) (s : Set X) (hs : s.Finite)
    (hexit : ∀ u ⊆ s, u.Nonempty → ∃ x ∈ u, σ.inv x ∉ u) :
    ∃ (B : RationalDifferenceConnection σ)
      (e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B),
      RegularizesOn e s (σ.hom '' s) := by
  by_cases hn : s.Nonempty
  · obtain ⟨x, hx, hout⟩ := hexit s (Set.Subset.refl s) hn
    have hne : σ.hom x ≠ x := fun h ↦
      hout (by have := congrArg σ.inv h; rw [Scheme.hom_inv_apply] at this; exact this ▸ hx)
    obtain ⟨B, e, he⟩ := A.exists_regularizesOn_singleton_hom hX x hne
    obtain ⟨C, f, hf⟩ := exists_regularizesOn_image_hom B hX (s \ {x}) hs.sdiff
      (fun u hu ↦ hexit u (hu.trans Set.sdiff_subset))
    have h := he.trans hf (by
      rintro y (rfl : y = x) _
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, hzx⟩
        exact hout (by
          have : σ.inv y = z := by simpa only [Scheme.hom_inv_apply] using congrArg σ.inv hzx.symm
          exact this ▸ hz.1)
      · rw [σ.hom.isOpenEmbedding.injective.mem_set_image]
        simp)
    have hunion : {x} ∪ (s \ {x}) = s := by
      rw [Set.singleton_union, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx]
    have himg : {σ.hom x} ∪ σ.hom '' (s \ {x}) = σ.hom '' s := by
      rw [← Set.image_singleton, ← Set.image_union, hunion]
    rw [hunion, himg] at h
    exact ⟨C, e ≪≫ f, h⟩
  exact ⟨A, Iso.refl _, regularizesOn_refl_iff.mpr fun x hx ↦ (hn ⟨x, hx⟩).elim⟩
termination_by s.ncard
decreasing_by exact Set.ncard_sdiff_singleton_lt_of_mem hx hs

/-- If every periodic orbit leaves the support, the two orders of
regularizing in stages give the same model up to a unique horizontal comparison.
A second stage must not change the successor of a point regularized only in
the first stage. -/
theorem RegularizesOn.existsUnique_mapIso_trans
    {A B C D E : RationalDifferenceConnection σ}
    {e : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj B}
    {f : (toWithRationalHom σ).obj B ≅ (toWithRationalHom σ).obj C}
    {g : (toWithRationalHom σ).obj A ≅ (toWithRationalHom σ).obj D}
    {h : (toWithRationalHom σ).obj D ≅ (toWithRationalHom σ).obj E}
    (he : RegularizesOn e s s) (hf : RegularizesOn f t t)
    (hg : RegularizesOn g t t) (hh : RegularizesOn h s s)
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    (hst : ∀ x ∈ s, x ∉ t → σ.hom x ∉ t) (hts : ∀ x ∈ t, x ∉ s → σ.hom x ∉ s)
    (hexit : ∀ p ∈ Function.periodicPts (CodimensionOnePoint.isoCongr σ),
      ∃ n : ℕ, ((CodimensionOnePoint.isoCongr σ)^[n] p : X) ∉ s ∪ t) :
    ∃! φ : C ≅ E, (toWithRationalHom σ).mapIso φ = (e ≪≫ f).symm ≪≫ (g ≪≫ h) := by
  have hgh := hg.trans hh fun x hx hxs ↦ ⟨hxs, hts x hx hxs⟩
  rw [Set.union_comm] at hgh
  exact (he.trans hf fun x hx hxt ↦ ⟨hxt, hst x hx hxt⟩).existsUnique_mapIso hgh
    Set.Subset.rfl hX hexit

end Existence

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
