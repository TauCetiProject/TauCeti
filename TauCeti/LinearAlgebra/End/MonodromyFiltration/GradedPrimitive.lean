/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Decomposition

/-!
# The primitive decomposition of a monodromy grading

Let `V = ⨁ₖ G k` be a monodromy grading of an endomorphism `N`, centred at `c`
(`Module.End.IsMonodromyGrading`): `N` lowers the degree by two and `N ^ j` maps `G (c + j)`
isomorphically onto `G (c - j)`. The *primitive part* in degree `c + r` is
`P r = G (c + r) ∩ ker N ^ (r + 1)`, the module of the top vectors of the `N`-strings of length
`r + 1`. Every piece above the centre splits as `G (c + r) = N (G (c + r + 2)) ⊕ P r`, so the
kernel-image formula for the monodromy filtration gives `a ↦ ⨆_{k ≤ c + a} G k`, and the whole space
is the direct sum of the images of the primitive parts along their strings,
`V = ⨁_{a ≤ r} N ^ a (P r)`, where `N ^ a` is injective on `P r`.

This is the primitive decomposition of the graded pieces of a monodromy filtration
(`Module.End.IsMonodromyFiltration.isInternal_map_comap_primitivePart`) for a filtration split by a
grading, where it takes place in `V` itself. It shows that `N` can be reconstructed from its
primitive parts: linear equivalences between the primitive parts of two monodromy gradings glue to a
linear equivalence of the spaces which intertwines the two endomorphisms.

## Main definitions

* `Module.End.gradedPrimitivePart N c G r`: the primitive part `P r = G (c + r) ∩ ker N ^ (r + 1)`.
* `Module.End.IsMonodromyGrading.primitiveEquiv`: the linear equivalence `⨁_{a ≤ r} P r ≃ V` given
  by `N ^ a` on the summand `(r, a)`.
* `Module.End.IsMonodromyGrading.congr`: the linear equivalence between the spaces of two monodromy
  gradings glued from linear equivalences between their primitive parts.

## Main results

* `Module.End.IsMonodromyGrading.map_sup_gradedPrimitivePart` and
  `Module.End.IsMonodromyGrading.disjoint_map_gradedPrimitivePart`: the splitting
  `G (c + r) = N (G (c + r + 2)) ⊕ P r`.
* `Module.End.IsMonodromyGrading.monodromyFiltration_eq_biSup_le`: the monodromy filtration in
  degree `a` is the sum of the graded pieces of degree at most `c + a`.
* `Module.End.IsMonodromyGrading.isInternal_map_pow_gradedPrimitivePart`: the primitive
  decomposition `V = ⨁_{a ≤ r} N ^ a (P r)`.
* `Module.End.IsMonodromyGrading.linearMap_ext`: a linear map is determined by its values on the
  strings of the primitive vectors.
* `Module.End.IsMonodromyGrading.congr_pow_apply` and
  `Module.End.IsMonodromyGrading.congr_apply_apply`: the glued equivalence sends `N ^ a x` to
  `N' ^ a (e r x)` for `x` in `P r`, and it intertwines `N` and `N'`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), §1.6, 1.6.4.
-/

public section

open Submodule DirectSum

namespace Module.End

variable {R V V' : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V']
  [Module R V'] {N : Module.End R V} {N' : Module.End R V'} {c c' : ℤ} {G : ℤ → Submodule R V}
  {G' : ℤ → Submodule R V'}

/-- The **primitive part** in degree `c + r` of a family `G` of subspaces: the vectors of
`G (c + r)` killed by `N ^ (r + 1)`. For a monodromy grading centred at `c` these are the top
vectors of the `N`-strings of length `r + 1`. -/
def gradedPrimitivePart (N : Module.End R V) (c : ℤ) (G : ℤ → Submodule R V) (r : ℕ) :
    Submodule R V :=
  G (c + r) ⊓ LinearMap.ker (N ^ (r + 1))

@[simp]
theorem mem_gradedPrimitivePart {r : ℕ} {x : V} :
    x ∈ N.gradedPrimitivePart c G r ↔ x ∈ G (c + r) ∧ (N ^ (r + 1)) x = 0 := by
  rw [gradedPrimitivePart, mem_inf, LinearMap.mem_ker]

/-- The primitive part in degree `c + r` lies in the piece of that degree. -/
theorem gradedPrimitivePart_le (r : ℕ) : N.gradedPrimitivePart c G r ≤ G (c + r) :=
  fun _ hx ↦ (mem_gradedPrimitivePart.1 hx).1

namespace IsMonodromyGrading

/-- Every vector of the piece of degree `c + r` is the sum of a value of `N` on the piece of degree
`c + r + 2` and a primitive vector. -/
theorem map_sup_gradedPrimitivePart (h : N.IsMonodromyGrading c G) (r : ℕ) :
    (G (c + (r + 2 : ℕ))).map N ⊔ N.gradedPrimitivePart c G r = G (c + r) := by
  have hle : (G (c + (r + 2 : ℕ))).map N ≤ G (c + r) :=
    (h.map_le _).trans_eq (by congr 1; push_cast; ring)
  refine le_antisymm (sup_le hle (gradedPrimitivePart_le r)) fun x hx ↦ ?_
  -- `N ^ (r + 1) x` lies in the piece of degree `c - (r + 2)`, so it is `N ^ (r + 2) z`.
  have hx' : (N ^ (r + 1)) x ∈ G (c - (r + 2 : ℕ)) := by
    have := map_pow_le_of_map_le h.map_le (r + 1) (c + r) (mem_map_of_mem hx)
    rwa [show c + r - 2 * ((r + 1 : ℕ) : ℤ) = c - (r + 2 : ℕ) by push_cast; ring] at this
  obtain ⟨z, hz, hzx⟩ := h.le_map_pow (r + 2) hx'
  refine mem_sup.2 ⟨N z, mem_map_of_mem hz, x - N z, mem_gradedPrimitivePart.2
    ⟨sub_mem hx (hle (mem_map_of_mem hz)), ?_⟩, add_sub_cancel _ _⟩
  rw [map_sub, ← hzx, pow_succ N (r + 1), _root_.mul_apply_eq_comp, sub_self]

/-- A primitive vector which is a value of `N` on the piece two degrees higher is zero. -/
theorem disjoint_map_gradedPrimitivePart (h : N.IsMonodromyGrading c G) (r : ℕ) :
    Disjoint ((G (c + (r + 2 : ℕ))).map N) (N.gradedPrimitivePart c G r) := by
  rw [disjoint_def]
  rintro _ ⟨z, hz, rfl⟩ hNz
  rw [h.eq_zero_of_pow_apply_eq_zero le_rfl hz, map_zero]
  simpa [pow_succ N (r + 1)] using (mem_gradedPrimitivePart.1 hNz).2

/-- The image `N ^ a (P r)` lies in the piece of degree `c + r - 2 a`. -/
theorem map_pow_gradedPrimitivePart_le (h : N.IsMonodromyGrading c G) (r a : ℕ) :
    (N.gradedPrimitivePart c G r).map (N ^ a) ≤ G (c + r - 2 * a) :=
  (map_mono (gradedPrimitivePart_le r)).trans (map_pow_le_of_map_le h.map_le a _)

/-- A monodromy grading of a Noetherian module vanishes in large degrees. -/
private theorem exists_eq_bot_of_lt [IsNoetherian R V] (h : N.IsMonodromyGrading c G) :
    ∃ B : ℤ, ∀ k, B < k → G k = ⊥ := by
  obtain ⟨B, hB⟩ := (WellFoundedGT.finite_ne_bot_of_iSupIndep
    h.isInternal.submodule_iSupIndep).bddAbove
  exact ⟨B, fun k hk ↦ by_contra fun hk' ↦ absurd (hB hk') (by omega)⟩

/-- **The monodromy filtration of a grading**, in degree `a`. For a monodromy grading `G` of `N`
centred at `c`, the monodromy filtration of `N`, centred at `0`, is the sum of the pieces of degree
at most `c + a`. -/
theorem monodromyFiltration_eq_biSup_le [IsNoetherian R V] (h : N.IsMonodromyGrading c G) (a : ℤ) :
    N.monodromyFiltration a = ⨆ k ≤ c + a, G k := by
  have hF := h.isMonodromyFiltration
  refine le_antisymm (N.monodromyFiltration_le_iff.2 ?_) (iSup₂_le fun k hk ↦ ?_)
  · rintro i j rfl _ ⟨hx, y, rfl⟩
    have hy : y ∈ LinearMap.ker (N ^ (i + j + 1)) := by
      rwa [SetLike.mem_coe, LinearMap.mem_ker, ← _root_.mul_apply_eq_comp, ← pow_add,
        add_right_comm] at hx
    exact hF.le_comap_pow (by push_cast; omega) (hF.ker_pow_succ_le (i + j) hy)
  -- Above the centre, use `G (c + r) = N (G (c + r + 2)) ⊕ P r` and descending induction.
  obtain ⟨B, hB⟩ := h.exists_eq_bot_of_lt
  have hup (m : ℕ) : ∀ r : ℕ, B < c + r + 2 * m → G (c + r) ≤ N.monodromyFiltration r := by
    induction m with
    | zero => exact fun r hr ↦ by simp [hB (c + r) (by omega)]
    | succ m ih =>
      intro r hr
      rw [← h.map_sup_gradedPrimitivePart r]
      refine sup_le ((Submodule.map_mono (ih (r + 2) (by push_cast at hr ⊢; omega))).trans
        ((N.map_monodromyFiltration_le _).trans_eq (by push_cast; ring_nf))) fun x hx ↦ ?_
      simpa using N.ker_pow_le_monodromyFiltration (r + 1) (mem_gradedPrimitivePart.1 hx).2
  have hup' (r : ℕ) : G (c + r) ≤ N.monodromyFiltration r := hup (B - c).toNat.succ r (by omega)
  refine le_trans ?_ (N.monodromyFiltration_mono (show k - c ≤ a by omega))
  rcases le_total c k with hk | hk <;> obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
  · rw [show k = c + j by omega, add_sub_cancel_left]
    exact hup' j
  · rw [show k = c - j by omega, ← h.map_pow_eq]
    exact (Submodule.map_mono (hup' j)).trans
      ((N.map_pow_monodromyFiltration_le j j).trans_eq (by congr 1; ring))

variable [IsNoetherian R V]

/-- The images of the primitive parts along their strings span the space. -/
private theorem iSup_map_pow_gradedPrimitivePart (h : N.IsMonodromyGrading c G) :
    ⨆ p : {p : ℕ × ℕ // p.2 ≤ p.1}, (N.gradedPrimitivePart c G p.val.1).map (N ^ p.val.2) = ⊤ := by
  set S := ⨆ p : {p : ℕ × ℕ // p.2 ≤ p.1}, (N.gradedPrimitivePart c G p.val.1).map (N ^ p.val.2)
  have hP (r a : ℕ) : (N.gradedPrimitivePart c G r).map (N ^ a) ≤ S := by
    by_cases ha : a ≤ r
    · exact le_iSup (fun p : {p : ℕ × ℕ // p.2 ≤ p.1} ↦
        (N.gradedPrimitivePart c G p.val.1).map (N ^ p.val.2)) ⟨(r, a), ha⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [pow_map_zero_of_le (by omega) (mem_gradedPrimitivePart.1 hx).2]
      exact zero_mem _
  -- Descending induction on the degree above the centre.
  obtain ⟨B, hB⟩ := h.exists_eq_bot_of_lt
  have hup (m : ℕ) : ∀ r a : ℕ, B < c + r + 2 * m → (G (c + r)).map (N ^ a) ≤ S := by
    induction m with
    | zero => exact fun r a hr ↦ by simp [hB (c + r) (by omega)]
    | succ m ih =>
      intro r a hr
      rw [← h.map_sup_gradedPrimitivePart r, Submodule.map_sup, ← Submodule.map_comp,
        ← Module.End.mul_eq_comp, ← pow_succ]
      exact sup_le (ih (r + 2) (a + 1) (by push_cast at hr ⊢; omega)) (hP r a)
  have hup' (r a : ℕ) : (G (c + r)).map (N ^ a) ≤ S := hup (B - c).toNat.succ r a (by omega)
  rw [eq_top_iff, ← h.isInternal.submodule_iSup_eq_top]
  refine iSup_le fun k ↦ ?_
  rcases le_total c k with hk | hk <;> obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
  · rw [show k = c + j by omega]
    simpa [Module.End.one_eq_id] using hup' j 0
  · rw [show k = c - j by omega, ← h.map_pow_eq]
    exact hup' j j

/-- The images of the primitive parts along their strings are independent: if a finite sum of
vectors `N ^ a (y (r, a))` with `y (r, a)` in `P r` and `a ≤ r` is zero, then every `y (r, a)` is
zero. -/
private theorem eq_zero_of_sum_pow_apply_eq_zero (h : N.IsMonodromyGrading c G)
    (s : Finset (ℕ × ℕ)) (y : ℕ × ℕ → V) (hs : ∀ p ∈ s, p.2 ≤ p.1)
    (hy : ∀ p ∈ s, y p ∈ N.gradedPrimitivePart c G p.1)
    (hsum : ∑ p ∈ s, (N ^ p.2) (y p) = 0) : ∀ p ∈ s, y p = 0 := by
  have hind := h.isInternal.submodule_iSupIndep
  -- The sum over the pairs `(r, a)` of a fixed degree `c + r - 2 a = i` is zero.
  let deg (p : ℕ × ℕ) : ℤ := c + p.1 - 2 * p.2
  have hdeg (p : ℕ × ℕ) (hp : p ∈ s) : (N ^ p.2) (y p) ∈ G (deg p) :=
    h.map_pow_gradedPrimitivePart_le _ _ (mem_map_of_mem (hy p hp))
  intro p hp
  have hfiber : ∑ q ∈ s with deg q = deg p, (N ^ q.2) (y q) = 0 := by
    refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 hind (s.image deg)
      (fun i ↦ ∑ q ∈ s with deg q = i, (N ^ q.2) (y q)) (fun i _ ↦ sum_mem fun q hq ↦ ?_) ?_ _
      (Finset.mem_image_of_mem deg hp)
    · obtain ⟨hqs, rfl⟩ := Finset.mem_filter.1 hq
      exact hdeg q hqs
    · rw [Finset.sum_fiberwise_of_maps_to fun q hq ↦ Finset.mem_image_of_mem deg hq, hsum]
  -- By the independence of the primitive decomposition of the graded pieces of the monodromy
  -- filtration, each of its terms lies in the previous step, which is independent of `G (deg p)`.
  have hmem := h.isMonodromyFiltration.pow_apply_mem_of_sum_mem (i := deg p)
    (s.subtype fun q ↦ (q.1 : ℤ) - 2 * q.2 = deg p - c) (fun q ↦ y q) (fun q hq ↦ ?_) ?_
    ⟨p, by simp only [deg]; ring⟩ (by simpa using hp)
  · have h0 : (N ^ p.2) (y p) = 0 := disjoint_def.1
      (hind.disjoint_biSup (x := deg p) (y := Set.Iic (deg p - 1)) (by simp)) _ (hdeg p hp) hmem
    exact h.eq_zero_of_pow_apply_eq_zero (hs p hp) (gradedPrimitivePart_le _ (hy p hp)) h0
  · obtain ⟨hqG, hqN⟩ := mem_gradedPrimitivePart.1 (hy q (by simpa using hq))
    refine ⟨le_iSup₂ (f := fun k (_ : k ≤ c + (q.val.1 : ℤ)) ↦ G k) _ le_rfl hqG, ?_⟩
    rw [SetLike.mem_coe, mem_comap, hqN]
    exact zero_mem _
  · convert zero_mem (⨆ k ≤ deg p - 1, G k)
    rw [← hfiber, Finset.sum_subtype_eq_sum_filter (f := fun q ↦ (N ^ q.2) (y q))]
    exact Finset.sum_congr (Finset.filter_congr fun q _ ↦ by simp only [deg]; omega) fun _ _ ↦ rfl

/-- The map `⨁_{a ≤ r} P r → V` given by `N ^ a` on the summand `(r, a)` is bijective. -/
private theorem bijective_toModule (h : N.IsMonodromyGrading c G) :
    Function.Bijective (toModule R _ V fun p : {p : ℕ × ℕ // p.2 ≤ p.1} ↦
      (N ^ p.val.2).domRestrict (N.gradedPrimitivePart c G p.val.1)) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf ↦ DirectSum.ext fun p ↦ ?_
    -- Extend the components of `f` by zero to all pairs of natural numbers.
    let y (q : ℕ × ℕ) : V := if hq : q.2 ≤ q.1 then f ⟨q, hq⟩ else 0
    have hy (q : {p : ℕ × ℕ // p.2 ≤ p.1}) : y q = f q := by simp [y, q.property]
    by_cases hp : p ∈ DFinsupp.support f
    · have := h.eq_zero_of_sum_pow_apply_eq_zero
        ((DFinsupp.support f).map (Function.Embedding.subtype _)) y (by simp +contextual)
        (fun q hq ↦ ?_) ?_ p (Finset.mem_map_of_mem _ hp)
      · simpa [hy] using this
      · obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hq
        exact (hy q).symm ▸ (f q).property
      · rw [Finset.sum_map, ← hf, toModule, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply,
          DFinsupp.sum]
        exact Finset.sum_congr rfl fun q _ ↦ by simp [hy]
    · simpa using hp
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← h.iSup_map_pow_gradedPrimitivePart]
    refine iSup_le fun p ↦ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨lof R _ _ p ⟨x, hx⟩, by simp⟩

/-- **The primitive decomposition of a monodromy grading**, as a linear equivalence
`⨁_{a ≤ r} P r ≃ V`: on the summand indexed by the pair `(r, a)` it is `N ^ a`. -/
noncomputable def primitiveEquiv (h : N.IsMonodromyGrading c G) :
    (⨁ p : {p : ℕ × ℕ // p.2 ≤ p.1}, N.gradedPrimitivePart c G p.val.1) ≃ₗ[R] V :=
  LinearEquiv.ofBijective _ h.bijective_toModule

@[simp]
theorem primitiveEquiv_lof (h : N.IsMonodromyGrading c G) (p : {p : ℕ × ℕ // p.2 ≤ p.1})
    (x : N.gradedPrimitivePart c G p.val.1) :
    h.primitiveEquiv (lof R _ (fun p : {p : ℕ × ℕ // p.2 ≤ p.1} ↦
      N.gradedPrimitivePart c G p.val.1) p x) = (N ^ p.val.2) x := by
  simp [primitiveEquiv]

/-- **The primitive decomposition of a monodromy grading** (Deligne, *Weil II*, 1.6.4): the space
is the internal direct sum of the images `N ^ a (P r)` of the primitive parts, over the pairs
`a ≤ r`. -/
theorem isInternal_map_pow_gradedPrimitivePart (h : N.IsMonodromyGrading c G) :
    DirectSum.IsInternal fun p : {p : ℕ × ℕ // p.2 ≤ p.1} ↦
      (N.gradedPrimitivePart c G p.val.1).map (N ^ p.val.2) := by
  have hbij (p : {p : ℕ × ℕ // p.2 ≤ p.1}) : Function.Bijective
      ((N ^ p.val.2).submoduleMap (N.gradedPrimitivePart c G p.val.1)) :=
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext <|
      h.eq_zero_of_pow_apply_eq_zero p.property (gradedPrimitivePart_le _ x.property)
        (congrArg Subtype.val hx), LinearMap.submoduleMap_surjective _ _⟩
  exact TauCeti.DirectSum.isInternal_of_lof (fun p ↦ LinearEquiv.ofBijective _ (hbij p))
    h.primitiveEquiv fun p x ↦ by simp

/-- Two linear maps out of the space of a monodromy grading are equal as soon as they agree on the
vectors `N ^ a x` with `x` primitive. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : V →ₗ[R] M}
    (h : N.IsMonodromyGrading c G)
    (hfg : ∀ r a, ∀ x ∈ N.gradedPrimitivePart c G r, f ((N ^ a) x) = g ((N ^ a) x)) : f = g := by
  rw [← LinearMap.eqLocus_eq_top, eq_top_iff, ← h.iSup_map_pow_gradedPrimitivePart]
  refine iSup_le fun p ↦ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hfg p.val.1 p.val.2 x hx

/-! ### Gluing equivalences of primitive parts -/

section Congr

variable [IsNoetherian R V'] (h : N.IsMonodromyGrading c G) (h' : N'.IsMonodromyGrading c' G')
  (e : ∀ r, N.gradedPrimitivePart c G r ≃ₗ[R] N'.gradedPrimitivePart c' G' r)

/-- Linear equivalences `e r` between the primitive parts of two monodromy gradings glue to a linear
equivalence of the spaces, which sends `N ^ a x` to `N' ^ a (e r x)` for every `x` in `P r`. -/
noncomputable def congr : V ≃ₗ[R] V' :=
  h.primitiveEquiv.symm.trans ((congrLinearEquiv fun p ↦ e p.val.1).trans h'.primitiveEquiv)

@[simp]
theorem congr_pow_apply (r a : ℕ) (x : N.gradedPrimitivePart c G r) :
    h.congr h' e ((N ^ a) x) = (N' ^ a) (e r x) := by
  by_cases ha : a ≤ r
  · have hx := h.primitiveEquiv_lof ⟨(r, a), ha⟩ x
    rw [congr, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← hx,
      LinearEquiv.symm_apply_apply, coe_congrLinearEquiv, lmap_lof, primitiveEquiv_lof,
      LinearEquiv.coe_toLinearMap]
  · -- Both sides vanish past the end of the string.
    rw [pow_map_zero_of_le (by omega) (mem_gradedPrimitivePart.1 x.property).2, map_zero,
      pow_map_zero_of_le (by omega) (mem_gradedPrimitivePart.1 (e r x).property).2]

/-- The equivalence glued from equivalences of the primitive parts intertwines the two
endomorphisms. -/
@[simp]
theorem congr_apply_apply (x : V) : h.congr h' e (N x) = N' (h.congr h' e x) := by
  refine LinearMap.congr_fun (f := (h.congr h' e).toLinearMap ∘ₗ N)
    (g := N' ∘ₗ (h.congr h' e).toLinearMap) (h.linearMap_ext fun r a x hx ↦ ?_) x
  have key (b : ℕ) := h.congr_pow_apply h' e r b ⟨x, hx⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← _root_.mul_apply_eq_comp, ← pow_succ', key]

end Congr

end IsMonodromyGrading

end Module.End
