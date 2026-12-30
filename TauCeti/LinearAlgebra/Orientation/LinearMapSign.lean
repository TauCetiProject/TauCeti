/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Basis
public import TauCeti.LinearAlgebra.Orientation.Prod

/-!
# The sign of a linear map between oriented spaces

For orientations `o` of `V` and `o'` of `W` with the same index type, the sign
`Orientation.linearMapSign o o' L` of a linear map `L : V → W` is `1` when `L` is an isomorphism
carrying `o` to `o'`, `-1` when it is an isomorphism not carrying `o` to `o'` (that is, carrying
`o` to `-o'` when `Fintype.card ι = finrank R W`), and `0` when it is not an isomorphism.

## Main results

* `Orientation.linearMapSign_eq_one_or_eq_neg_one_of_bijective`: an isomorphism has sign `±1`.
* `Orientation.exists_linearMapSign_eq_and_map_eq`, `Orientation.linearMapSign_eq_of_map_eq`: an
  isomorphism carries `o` to `o'` scaled by its sign, and the sign can be read off from the
  transported orientation.
* `Orientation.linearMapSign_neg_left`, `Orientation.linearMapSign_neg_right`: reversing either
  orientation reverses the sign.
* `Orientation.linearMapSign_eq_ite_mul_ite_mul`: changing either orientation multiplies the sign
  by the sign comparing the two orientations.
* `Orientation.linearMapSign_units_smul_right`: scaling the target orientation by a unit sign
  scales the sign.
* `Orientation.linearMapSign_map_map`: the sign is unchanged when the map is conjugated by linear
  equivalences of the source and the target and the orientations are transported along them.
* `Orientation.linearMapSign_reindex`: the sign is unchanged when both orientations are reindexed
  along the same equivalence.
* `Orientation.linearMapSign_eq_signBasis_mul_signBasis`: a map sending a basis `b` to a basis `b'`
  has sign the product of the signs of `b` and `b'` relative to the two orientations.
* `Orientation.linearMapSign_smul_of_pos`: a positive multiple of a map has the same sign.
* `Orientation.linearMapSign_comp`, `Orientation.linearMapSign_prodMap`: the sign is multiplicative
  under composition and under products of maps; `Orientation.linearMapSign_reindex_finCongr_comp`:
  also for orientations indexed by `Fin m`, `Fin n` and `Fin c` recast along `m = n = c`.
* `Orientation.linearMapSign_prod_comp_left`, `Orientation.linearMapSign_prod_comp_right`: if one
  component of a map to a product factors through an isomorphism, the sign of the isomorphism
  splits off.
* `Orientation.linearMapSign_prodAssoc_comp`: reassociating a triple product does not change the
  sign.
* `Orientation.linearMapSign_comp_of_det_pos`: composing with an endomorphism of the target of
  positive determinant does not change the sign; `Orientation.linearMapSign_prod_smul_smul_of_pos`:
  neither do positive multiples of the components of a map to a product.
* `Orientation.linearMapSign_mul_abs_det`: the sign of an endomorphism times the absolute value of
  its determinant is its determinant.
-/

public section

open Function Module

namespace Orientation

section CommRing

variable {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
  {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {ι : Type*}

open scoped Classical in
/-- The **sign of a linear map** `L : V → W` for orientations `o` of `V` and `o'` of `W`: `1`
when `L` is an isomorphism carrying `o` to `o'`, `-1` when it is an isomorphism not carrying `o`
to `o'`, and `0` when it is not an isomorphism. -/
noncomputable def linearMapSign (o : Orientation R V ι) (o' : Orientation R W ι)
    (L : V →ₗ[R] W) : ℤ :=
  if h : Bijective L then
    if Orientation.map ι (LinearEquiv.ofBijective L h) o = o' then 1 else -1
  else 0

variable {o : Orientation R V ι} {o' : Orientation R W ι} {L : V →ₗ[R] W}

open scoped Classical in
/-- For an isomorphism, the sign compares the orientation it carries `o` to with `o'`. -/
theorem linearMapSign_of_bijective (h : Bijective L) :
    linearMapSign o o' L =
      if Orientation.map ι (LinearEquiv.ofBijective L h) o = o' then 1 else -1 := by
  simp only [linearMapSign, h, ↓reduceDIte]

/-- A linear map that is not an isomorphism has sign `0`. -/
theorem linearMapSign_of_not_bijective (h : ¬Bijective L) : linearMapSign o o' L = 0 := by
  simp only [linearMapSign, h, ↓reduceDIte]

/-- **An isomorphism has sign `±1`.** -/
theorem linearMapSign_eq_one_or_eq_neg_one_of_bijective (h : Bijective L) :
    linearMapSign o o' L = 1 ∨ linearMapSign o o' L = -1 := by
  rw [linearMapSign_of_bijective h]
  split_ifs <;> simp

/-- **Reading off the sign.** If a linear equivalence `e` agrees with `L` and carries `o` to `o'`
scaled by a unit sign `u`, the sign of `L` is `u`. -/
theorem linearMapSign_eq_of_map_eq [IsDomain R] (e : V ≃ₗ[R] W) (he : ∀ v, e v = L v) {u : ℤˣ}
    (hu : Orientation.map ι e o = Units.map (Int.castRingHom R).toMonoidHom u • o') :
    linearMapSign o o' L = u := by
  have h : Bijective L := by
    rw [← funext he]
    exact e.bijective
  rw [linearMapSign_of_bijective h,
    show LinearEquiv.ofBijective L h = e from LinearEquiv.ext fun v ↦ (he v).symm, hu,
    intCast_units_smul_eq_ite]
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [(Module.Ray.ne_neg_self _).symm]

/-- **Conjugation invariance.** If `L' ∘ eV = eW ∘ L` for linear equivalences `eV : V ≃ V'` and
`eW : W ≃ W'`, the sign of `L'` for the orientations transported along `eV` and `eW` is the sign
of `L`. -/
theorem linearMapSign_map_map {V' W' : Type*} [AddCommGroup V'] [Module R V'] [AddCommGroup W']
    [Module R W'] (eV : V ≃ₗ[R] V') (eW : W ≃ₗ[R] W') {L' : V' →ₗ[R] W'}
    (hL : ∀ v, L' (eV v) = eW (L v)) :
    linearMapSign (Orientation.map ι eV o) (Orientation.map ι eW o') L' =
      linearMapSign o o' L := by
  have hL' : ⇑L' = eW ∘ L ∘ eV.symm := funext fun w ↦ by simpa using hL (eV.symm w)
  have hL'' : ⇑L = eW.symm ∘ L' ∘ eV := funext fun v ↦ by simp [hL]
  by_cases h : Bijective L
  · have h' : Bijective L' := by
      rw [hL']
      exact eW.bijective.comp (h.comp eV.symm.bijective)
    have hmap : eV.trans (LinearEquiv.ofBijective L' h') = (LinearEquiv.ofBijective L h).trans eW :=
      LinearEquiv.ext hL
    rw [linearMapSign_of_bijective h, linearMapSign_of_bijective h', ← map_trans, hmap, map_trans,
      (Orientation.map ι eW).injective.eq_iff]
  · have h' : ¬Bijective L' := fun h' ↦ h (by
      rw [hL'']
      exact eW.symm.bijective.comp (h'.comp eV.bijective))
    rw [linearMapSign_of_not_bijective h, linearMapSign_of_not_bijective h']

/-- **Reindexing.** The sign is unchanged when both orientations are reindexed along the same
equivalence of index types. -/
@[simp]
theorem linearMapSign_reindex {ι' : Type*} (e : ι ≃ ι') :
    linearMapSign (Orientation.reindex R V e o) (Orientation.reindex R W e o') L =
      linearMapSign o o' L := by
  by_cases h : Bijective L
  · rw [linearMapSign_of_bijective h, linearMapSign_of_bijective h, map_reindex,
      (Orientation.reindex R W e).injective.eq_iff]
  · rw [linearMapSign_of_not_bijective h, linearMapSign_of_not_bijective h]

end CommRing

section Basis

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {ι : Type*}
  [Fintype ι] [DecidableEq ι] {L : V →ₗ[R] W}

/-- **The sign of a map between bases.** If `L` sends each vector of a basis `b` of `V` to the
corresponding vector of a basis `b'` of `W`, its sign is the product of the signs of `b` relative
to `o` and of `b'` relative to `o'`. -/
theorem linearMapSign_eq_signBasis_mul_signBasis (o : Orientation R V ι) (o' : Orientation R W ι)
    (b : Basis ι R V) (b' : Basis ι R W) (hL : ∀ i, L (b i) = b' i) :
    linearMapSign o o' L = (signBasis o b * signBasis o' b' : ℤˣ) := by
  classical
  -- `L` is the linear equivalence `b.equiv b'` matching the two bases.
  set e := b.equiv b' (Equiv.refl ι)
  have hLe : L = e.toLinearMap := b.ext fun i ↦ by simp [e, hL]
  have hb : Bijective L := hLe ▸ e.bijective
  have hmap : LinearEquiv.ofBijective L hb = e := LinearEquiv.ext fun v ↦ by
    rw [LinearEquiv.ofBijective_apply, hLe, LinearEquiv.coe_toLinearMap]
  have hbe : b.map e = b' := Basis.eq_of_apply_eq fun i ↦ by simp [e]
  have hmo : Orientation.map ι e b.orientation = b'.orientation := by
    rw [← Basis.orientation_map, hbe]
  rw [linearMapSign_of_bijective hb, hmap]
  rcases b.orientation_eq_or_eq_neg o with rfl | rfl <;>
    rcases b'.orientation_eq_or_eq_neg o' with rfl | rfl <;>
    simp [hmo, Orientation.map_neg, Module.Ray.ne_neg_self, (Module.Ray.ne_neg_self _).symm]

end Basis

section Field

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {ι : Type*}
  [Fintype ι] {o : Orientation R V ι} {o' : Orientation R W ι} {L : V →ₗ[R] W}

/-- **The sign as a unit.** When the index type has the dimension of the target, an isomorphism
carries `o` to `o'` scaled by a unit sign `u`, and its sign is `u`. -/
theorem exists_linearMapSign_eq_and_map_eq (hι : Fintype.card ι = finrank R W)
    (h : Bijective L) :
    ∃ u : ℤˣ, linearMapSign o o' L = u ∧
      Orientation.map ι (LinearEquiv.ofBijective L h) o =
        Units.map (Int.castRingHom R).toMonoidHom u • o' := by
  classical
  refine ⟨if Orientation.map ι (LinearEquiv.ofBijective L h) o = o' then 1 else -1, ?_,
    (intCast_units_smul_ite_eq _ _ hι).symm⟩
  rw [linearMapSign_of_bijective h]
  split_ifs <;> simp

/-- **Reversing the orientation at the source reverses the sign**, when the index type has the
dimension of the target. -/
theorem linearMapSign_neg_left (hι : Fintype.card ι = finrank R W) :
    linearMapSign (-o) o' L = -linearMapSign o o' L := by
  by_cases h : Bijective L
  · rw [linearMapSign_of_bijective h, linearMapSign_of_bijective h, Orientation.map_neg]
    exact ite_neg_eq_eq_neg_ite hι
  · rw [linearMapSign_of_not_bijective h, linearMapSign_of_not_bijective h, neg_zero]

/-- **Reversing the orientation at the target reverses the sign**, when the index type has the
dimension of the target. -/
theorem linearMapSign_neg_right (hι : Fintype.card ι = finrank R W) :
    linearMapSign o (-o') L = -linearMapSign o o' L := by
  by_cases h : Bijective L
  · rw [linearMapSign_of_bijective h, linearMapSign_of_bijective h]
    exact ite_eq_neg_eq_neg_ite hι
  · rw [linearMapSign_of_not_bijective h, linearMapSign_of_not_bijective h, neg_zero]

/-- **Changing both orientations.** The sign of a map for orientations `o₁` and `o₂` is its sign
for `o` and `o'`, multiplied by the signs comparing `o₁` with `o` and `o₂` with `o'`, when the index
type has the dimension of both spaces. -/
theorem linearMapSign_eq_ite_mul_ite_mul (hW : Fintype.card ι = finrank R W)
    (hV : Fintype.card ι = finrank R V) (o₁ o : Orientation R V ι) (o₂ o' : Orientation R W ι)
    (L : V →ₗ[R] W) [Decidable (o₁ = o)] [Decidable (o₂ = o')] :
    linearMapSign o₁ o₂ L =
      (if o₁ = o then 1 else -1) * (if o₂ = o' then 1 else -1) * linearMapSign o o' L := by
  rcases o₁.eq_or_eq_neg_of_card_eq_finrank o hV with rfl | rfl <;>
    rcases o₂.eq_or_eq_neg_of_card_eq_finrank o' hW with rfl | rfl <;>
    simp [linearMapSign_neg_left hW, linearMapSign_neg_right hW, (Module.Ray.ne_neg_self _).symm]

/-- **Scaling the target orientation by a unit sign scales the sign**, when the index type has the
dimension of the target. -/
theorem linearMapSign_units_smul_right (hι : Fintype.card ι = finrank R W) (u : ℤˣ) :
    linearMapSign o (Units.map (Int.castRingHom R).toMonoidHom u • o') L =
      u * linearMapSign o o' L := by
  rw [intCast_units_smul_eq_ite]
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [ite_eq_left rfl, Units.val_one, one_mul]
  · rw [ite_eq_right (by decide), linearMapSign_neg_right hι, Units.val_neg, Units.val_one,
      neg_one_mul]

omit [Fintype ι] in
/-- **A positive multiple has the same sign**: a positive homothety of the target preserves every
orientation. -/
theorem linearMapSign_smul_of_pos [Finite ι] {c : R} (hc : 0 < c) :
    linearMapSign o o' (c • L) = linearMapSign o o' L := by
  have h := linearMapSign_map_map (o := o) (o' := o') (L := L) (L' := c • L)
    (LinearEquiv.refl R V) (LinearEquiv.smulOfNeZero R W c hc.ne') fun _ ↦ by simp
  rwa [Orientation.map_refl, Orientation.map_smulOfNeZero_of_pos o' hc] at h

omit [Fintype ι] in
/-- **The sign of the identity is `1`.** -/
@[simp]
theorem linearMapSign_id : linearMapSign o o (LinearMap.id : V →ₗ[R] V) = 1 :=
  linearMapSign_eq_of_map_eq (u := 1) (LinearEquiv.refl R V) (fun _ ↦ rfl) (by simp)

/-- **The sign is multiplicative under composition**: when the index type has the dimension of the
middle space `W`, the sign of `L' ∘ L`, for an isomorphism `L'`, is the product of the signs of `L`
and `L'` for any orientation of `W`. -/
theorem linearMapSign_comp {U : Type*} [AddCommGroup U] [Module R U] {o'' : Orientation R U ι}
    (hι : Fintype.card ι = finrank R W) {L' : W →ₗ[R] U} (hL' : Bijective L') :
    linearMapSign o o'' (L' ∘ₗ L) = linearMapSign o o' L * linearMapSign o' o'' L' := by
  by_cases hL : Bijective L
  · obtain ⟨u, hu, hmap⟩ := exists_linearMapSign_eq_and_map_eq (o := o) (o' := o') hι hL
    obtain ⟨u', hu', hmap'⟩ := exists_linearMapSign_eq_and_map_eq (o := o') (o' := o'')
      (hι.trans (LinearEquiv.ofBijective L' hL').finrank_eq) hL'
    rw [hu, hu', ← Units.val_mul]
    refine linearMapSign_eq_of_map_eq
      ((LinearEquiv.ofBijective L hL).trans (LinearEquiv.ofBijective L' hL')) (fun _ ↦ rfl) ?_
    rw [map_trans, hmap, map_units_smul, hmap', smul_smul, map_mul]
  · have h : ¬Bijective (L' ∘ₗ L) := fun h ↦ hL ((Bijective.of_comp_iff' hL' L).1 h)
    rw [linearMapSign_of_not_bijective h, linearMapSign_of_not_bijective hL, zero_mul]

/-- **The sign of a composite, with recast index types.** The sign is multiplicative under
composition (`Orientation.linearMapSign_comp`) also when the three orientations are indexed by
`Fin m`, `Fin n` and `Fin c` with `m = n = c` only propositionally, and are recast to match. -/
theorem linearMapSign_reindex_finCongr_comp {U : Type*} [AddCommGroup U] [Module R U] {m n c : ℕ}
    (o : Orientation R V (Fin m)) (o' : Orientation R W (Fin n)) (o'' : Orientation R U (Fin c))
    (hW : finrank R W = n) (hm : m = c) (hn : n = m) {L : V →ₗ[R] W} {L' : W →ₗ[R] U}
    (hL' : Bijective L') :
    (reindex R _ (finCongr hm) o).linearMapSign o'' (L' ∘ₗ L) =
      o.linearMapSign (reindex R _ (finCongr hn) o') L *
        o'.linearMapSign (reindex R _ (finCongr (hn.trans hm).symm) o'') L' := by
  subst hm hn
  simp only [finCongr_refl, reindex_refl, Equiv.refl_apply]
  exact linearMapSign_comp ((Fintype.card_fin _).trans hW.symm) hL'

/-- **Endomorphisms of positive determinant do not change the sign**: when the index type has the
dimension of the target, composing a map with an endomorphism of the target of positive
determinant leaves its sign unchanged. -/
theorem linearMapSign_comp_of_det_pos [FiniteDimensional R W] (hι : Fintype.card ι = finrank R W)
    {A : W →ₗ[R] W} (hA : 0 < LinearMap.det A) :
    linearMapSign o o' (A ∘ₗ L) = linearMapSign o o' L := by
  have h := linearMapSign_map_map (o := o) (o' := o') (L := L) (L' := A ∘ₗ L)
    (LinearEquiv.refl R V) (A.equivOfDetNeZero hA.ne') fun _ ↦ rfl
  rwa [Orientation.map_refl, (o'.map_eq_iff_det_pos _ hι).2 hA] at h

/-- **The sign of an endomorphism and its determinant.** When the index type has the dimension of
`V`, the sign of an endomorphism `L` of `V` relative to a single orientation, times the absolute
value of its determinant, is its determinant. -/
theorem linearMapSign_mul_abs_det [FiniteDimensional R V] (hι : Fintype.card ι = finrank R V)
    (o : Orientation R V ι) (L : V →ₗ[R] V) :
    (linearMapSign o o L : R) * |LinearMap.det L| = LinearMap.det L := by
  by_cases hL : Bijective L
  · have h := o.map_eq_iff_det_pos (LinearEquiv.ofBijective L hL) hι
    rw [show ((LinearEquiv.ofBijective L hL : V ≃ₗ[R] V) : V →ₗ[R] V) = L from
      LinearMap.ext (LinearEquiv.ofBijective_apply L)] at h
    have hdet : LinearMap.det L ≠ 0 := (LinearEquiv.ofBijective L hL).isUnit_det'.ne_zero
    rw [linearMapSign_of_bijective hL]
    split_ifs with h'
    · rw [abs_of_pos (h.1 h')]
      simp
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 fun h0 ↦ h' (h.2 h0)) hdet)]
      simp
  · have hdet : LinearMap.det L = 0 := by
      by_contra hdet
      exact hL (L.equivOfDetNeZero hdet).bijective
    simp [hdet]

/-- **Positive multiples of the components do not change the sign**: when the index type has the
dimension of the target, the sign of `v ↦ (a L v, b L' v)` for `a, b > 0` is that of
`v ↦ (L v, L' v)`. -/
theorem linearMapSign_prod_smul_smul_of_pos {U : Type*} [AddCommGroup U] [Module R U]
    [FiniteDimensional R W] [FiniteDimensional R U] {o'' : Orientation R (W × U) ι}
    (hι : Fintype.card ι = finrank R (W × U)) {L' : V →ₗ[R] U} {a b : R} (ha : 0 < a)
    (hb : 0 < b) :
    linearMapSign o o'' ((a • L).prod (b • L')) = linearMapSign o o'' (L.prod L') := by
  have h : 0 < LinearMap.det ((a • LinearMap.id : W →ₗ[R] W).prodMap
      (b • LinearMap.id : U →ₗ[R] U)) := by
    rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id,
      LinearMap.det_id]
    positivity
  have hL : (a • L).prod (b • L') =
      ((a • LinearMap.id : W →ₗ[R] W).prodMap (b • LinearMap.id : U →ₗ[R] U)) ∘ₗ L.prod L' :=
    LinearMap.ext fun _ ↦ by simp
  rw [hL]
  exact linearMapSign_comp_of_det_pos (o := o) (o' := o'') (L := L.prod L') hι h

section Prod

variable {E F E' F' : Type*} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup E'] [Module R E'] [AddCommGroup F'] [Module R F'] [FiniteDimensional R E]
  [FiniteDimensional R F] [FiniteDimensional R E'] [FiniteDimensional R F'] {m n : ℕ}

/-- **The sign is multiplicative under products**: for the product orientations, the sign of
`L × L'` is the product of the signs of `L` and of `L'`. -/
theorem linearMapSign_prodMap (o : Orientation R E (Fin m)) (p : Orientation R F (Fin n))
    (o' : Orientation R E' (Fin m)) (p' : Orientation R F' (Fin n)) (hE : finrank R E = m)
    (hF : finrank R F = n) (hE' : finrank R E' = m) (hF' : finrank R F' = n) (L : E →ₗ[R] E')
    (L' : F →ₗ[R] F') :
    linearMapSign (o.prod p hE hF) (o'.prod p' hE' hF') (L.prodMap L') =
      linearMapSign o o' L * linearMapSign p p' L' := by
  by_cases h : Bijective L ∧ Bijective L'
  · obtain ⟨hL, hL'⟩ := h
    obtain ⟨u, hu, hmap⟩ := exists_linearMapSign_eq_and_map_eq (o := o) (o' := o')
      ((Fintype.card_fin m).trans hE'.symm) hL
    obtain ⟨u', hu', hmap'⟩ := exists_linearMapSign_eq_and_map_eq (o := p) (o' := p')
      ((Fintype.card_fin n).trans hF'.symm) hL'
    rw [hu, hu', ← Units.val_mul]
    refine linearMapSign_eq_of_map_eq
      ((LinearEquiv.ofBijective L hL).prodCongr (LinearEquiv.ofBijective L' hL')) (fun _ ↦ rfl) ?_
    rw [map_prod]
    simp only [hmap, hmap']
    rw [prod_units_smul_left, prod_units_smul_right, smul_smul, map_mul]
  · have hLL' : ¬Bijective (L.prodMap L') := fun hb ↦ h (Prod.map_bijective.1 hb)
    rw [linearMapSign_of_not_bijective hLL']
    rcases not_and_or.1 h with hL | hL'
    · rw [linearMapSign_of_not_bijective hL, zero_mul]
    · rw [linearMapSign_of_not_bijective hL', mul_zero]

/-- **The sign of a map to a product whose second component factors**: if the second component of
`v ↦ (L v, B (L' v))` factors through `F` followed by an isomorphism `B : F → F'`, the sign for the
product orientation of `o₁` and `p'` is the sign of `v ↦ (L v, L' v)` for the product of `o₁` and
`p`, times the sign of `B`. The index types of the product orientations and of `p'` are recast to
those of `o` and of `p`. -/
theorem linearMapSign_prod_comp_right {k n' : ℕ} (o : Orientation R V (Fin k))
    (o₁ : Orientation R E (Fin m)) (p : Orientation R F (Fin n)) (p' : Orientation R F' (Fin n'))
    (hE : finrank R E = m) (hF : finrank R F = n) (hF' : finrank R F' = n') (hk : m + n = k)
    (hn : n' = n) (L : V →ₗ[R] E) (L' : V →ₗ[R] F) {B : F →ₗ[R] F'} (hB : Bijective B) :
    linearMapSign o (reindex R _ (finCongr ((congrArg (m + ·) hn).trans hk)) (o₁.prod p' hE hF'))
        (L.prod (B ∘ₗ L')) =
      linearMapSign o (reindex R _ (finCongr hk) (o₁.prod p hE hF)) (L.prod L') *
        linearMapSign p (reindex R _ (finCongr hn) p') B := by
  subst hn hk
  simp only [finCongr_refl, reindex_refl, Equiv.refl_apply]
  have h := linearMapSign_comp (o := o) (o' := o₁.prod p hE hF) (o'' := o₁.prod p' hE hF')
    (L := L.prod L') (by rw [Fintype.card_fin, finrank_prod, hE, hF])
    (L' := LinearMap.id.prodMap B) (Prod.map_bijective.2 ⟨bijective_id, hB⟩)
  rwa [linearMapSign_prodMap, linearMapSign_id, one_mul] at h

/-- **The sign of a map to a product whose first component factors**: if the first component of
`v ↦ (B (L v), L' v)` factors through `E` followed by an isomorphism `B : E → E'`, the sign for the
product orientation of `o'` and `p` is the sign of `v ↦ (L v, L' v)` for the product of `o₁` and
`p`, times the sign of `B`. The index types of the product orientations and of `o'` are recast to
those of `o` and of `o₁`. -/
theorem linearMapSign_prod_comp_left {k m' : ℕ} (o : Orientation R V (Fin k))
    (o₁ : Orientation R E (Fin m)) (o' : Orientation R E' (Fin m')) (p : Orientation R F (Fin n))
    (hE : finrank R E = m) (hE' : finrank R E' = m') (hF : finrank R F = n) (hk : m + n = k)
    (hm : m' = m) (L : V →ₗ[R] E) (L' : V →ₗ[R] F) {B : E →ₗ[R] E'} (hB : Bijective B) :
    linearMapSign o (reindex R _ (finCongr ((congrArg (· + n) hm).trans hk)) (o'.prod p hE' hF))
        ((B ∘ₗ L).prod L') =
      linearMapSign o (reindex R _ (finCongr hk) (o₁.prod p hE hF)) (L.prod L') *
        linearMapSign o₁ (reindex R _ (finCongr hm) o') B := by
  subst hm hk
  simp only [finCongr_refl, reindex_refl, Equiv.refl_apply]
  have h := linearMapSign_comp (o := o) (o' := o₁.prod p hE hF) (o'' := o'.prod p hE' hF)
    (L := L.prod L') (by rw [Fintype.card_fin, finrank_prod, hE, hF])
    (L' := B.prodMap LinearMap.id) (Prod.map_bijective.2 ⟨hB, bijective_id⟩)
  rwa [linearMapSign_prodMap, linearMapSign_id, mul_one] at h

/-- **The sign is unchanged by reassociating a triple product**: the sign of a map
`L : V → (E × F) × G` for the product orientation `(o₁ × o₂) × o₃` is that of `L` followed by the
reassociation `(E × F) × G ≃ E × (F × G)`, for the product orientation `o₁ × (o₂ × o₃)`. The index
types of the product orientations are recast to that of `o`. -/
theorem linearMapSign_prodAssoc_comp {G : Type*} [AddCommGroup G] [Module R G]
    [FiniteDimensional R G] {k p : ℕ}
    (o : Orientation R V (Fin k)) (o₁ : Orientation R E (Fin m)) (o₂ : Orientation R F (Fin n))
    (o₃ : Orientation R G (Fin p)) (hE : finrank R E = m) (hF : finrank R F = n)
    (hG : finrank R G = p) (hk : m + (n + p) = k) (L : V →ₗ[R] (E × F) × G) :
    linearMapSign o (reindex R _ (finCongr hk)
        (o₁.prod (o₂.prod o₃ hF hG) hE (by rw [finrank_prod, hF, hG])))
        ((LinearEquiv.prodAssoc R E F G).toLinearMap ∘ₗ L) =
      linearMapSign o (reindex R _ (finCongr ((add_assoc m n p).trans hk))
        ((o₁.prod o₂ hE hF).prod o₃ (by rw [finrank_prod, hE, hF]) hG)) L := by
  have h := linearMapSign_map_map (o := o)
    (o' := reindex R _ (finCongr ((add_assoc m n p).trans hk))
      ((o₁.prod o₂ hE hF).prod o₃ (by rw [finrank_prod, hE, hF]) hG)) (L := L)
    (LinearEquiv.refl R V) (LinearEquiv.prodAssoc R E F G)
    (L' := (LinearEquiv.prodAssoc R E F G).toLinearMap ∘ₗ L) fun _ ↦ rfl
  rwa [map_refl, map_reindex, map_prodAssoc_prod, reindex_finCongr_reindex_finCongr] at h

end Prod

end Field

end Orientation
