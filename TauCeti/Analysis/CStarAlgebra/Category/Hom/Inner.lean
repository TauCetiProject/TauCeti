/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.CStarAlgebra.Category.Simple
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
import TauCeti.Analysis.CStarAlgebra.Category.Idempotent
import TauCeti.Analysis.CStarAlgebra.Category.Order
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# The inner product on arrows out of a simple object of a C*-category

Let `z` be an object of a C*-category with scalar endomorphisms. For arrows `f g : z ⟶ X` the
endomorphism `f† g` of `z`, which is `g ≫ dagger f` in categorical notation, is a scalar. This
defines an inner product on `z ⟶ X`, conjugate linear in `f` and linear in `g`, whose norm is the
norm of the C*-category (`TauCeti.CStarCategory.homInnerProductSpace`).

Orthonormal families in `z ⟶ X` are the families of isometries with mutually orthogonal ranges.
If `X` is the orthogonal sum of objects `s i` with scalar endomorphisms, the isometries
`s i ⟶ X` for the summands isomorphic to `z`, transported to `z` along any unitaries, form an
orthonormal basis of `z ⟶ X`. Conversely, if `X` has a finite-dimensional endomorphism algebra and
the category has unitary splittings, every orthonormal basis of `z ⟶ X` consists of the isometries
of the copies of `z` in some orthogonal decomposition of `X`.

The normed structures on Hom spaces are not global instances (see `TauCeti.CStarCategory`), so
the inner product is not one either; statements introduce it with `letI`.

## Main declarations

* `TauCeti.CStarCategory.homInnerProductSpace`: the inner product space `z ⟶ X`.
* `TauCeti.CStarCategory.homInner_smul_id`: `⟪f, g⟫ • 𝟙 z = g ≫ dagger f`.
* `TauCeti.CStarCategory.homInner_comp_left`: `⟪f ≫ a, g⟫ = ⟪f, g ≫ dagger a⟫`.
* `TauCeti.CStarCategory.orthonormal_iff`: orthonormal families are the families of isometries with
  orthogonal ranges.
* `TauCeti.IsOrthogonalSum.homOrthonormalBasis`: the orthonormal basis given by the copies of `z` in
  an orthogonal decomposition.
* `TauCeti.IsOrthogonalSum.finrank_hom`: the dimension of `z ⟶ X` is the number of copies of `z`.
* `TauCeti.IsOrthogonalSum.isOrthogonalSum_orthonormalBasis`: orthonormal bases of the spaces
  `t k ⟶ X`, for representatives `t k` of the summands, form an orthogonal decomposition of `X`.
* `TauCeti.CStarCategory.exists_isOrthogonalSum_orthonormalBasis`: with unitary splittings and
  finite-dimensional `End X`, every orthonormal basis of `z ⟶ X` arises from an orthogonal
  decomposition of `X`.
* `TauCeti.CStarCategory.comp_sum_dagger_comp_orthonormalBasis_eq_self`: the projection
  `∑ k, b_k b_k†` of an orthonormal basis `b` acts as the identity on arrows out of `z`.
* `TauCeti.CStarCategory.sum_dagger_comp_orthonormalBasis_eq`: the projection `∑ k, b_k b_k†` does
  not depend on the orthonormal basis `b`.

## References

* P. Ghez, R. Lima, J. E. Roberts, *W\*-categories*, Pacific J. Math. 120 (1985), 79–109,
  Definition 1.1 and the text after it (p. 82): the inner product `(f, g) ↦ f† g` with values in
  the endomorphisms of the source.
* D. Penneys, *Unitary dual functors for unitary multitensor categories*, arXiv:1808.00323,
  Proposition 3.24: isometries out of copies of a simple object with orthogonal ranges.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u

namespace TauCeti

attribute [local instance] CStarCategory.normedAddCommGroup CStarCategory.normedSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
variable {z X : C} (hz : Function.Bijective (algebraMap ℂ (End z)))

namespace CStarCategory

variable (X) in
/-- For an object `z` with scalar endomorphisms, the arrows `z ⟶ X` form an inner product space
for the norm of the C*-category: `⟪f, g⟫` is the scalar `f† g`, that is `g ≫ dagger f`. It is not
an instance, since it depends on `hz` and since Hom norms are not instances. -/
abbrev homInnerProductSpace : InnerProductSpace ℂ (z ⟶ X) where
  __ := normedSpace z X
  inner f g := homPairingOfBijective hz X g (dagger f)
  norm_sq_eq_re_inner f := by
    have h : homPairingOfBijective hz X f (dagger f) = (‖f‖ : ℂ) ^ 2 :=
      (homPairingOfBijective_eq_iff _ _ _).2 (self_comp_dagger_eq_norm_sq_smul_id f hz.2)
    rw [h, ← Complex.ofReal_pow]
    exact (Complex.ofReal_re _).symm
  conj_inner_symm f g := by
    refine ((homPairingOfBijective_eq_iff _ _ _).2 ?_).symm
    rw [← dagger_dagger (g ≫ dagger f), dagger_comp, dagger_dagger,
      ← homPairingOfBijective_smul_id (hS := hz), dagger_smul, dagger_id, starRingEnd_apply]
  add_left f g h := by simp
  smul_left f g c := by simp

/-- The inner product `⟪f, g⟫` is the scalar of `f† g`, that is `g ≫ dagger f`. -/
@[reassoc, simp]
theorem homInner_smul_id (f g : z ⟶ X) :
    letI := homInnerProductSpace X hz
    inner ℂ f g • 𝟙 z = g ≫ dagger f :=
  homPairingOfBijective_smul_id g (dagger f)

/-- The inner product `⟪f, g⟫` takes the value `c` exactly when `f† g`, that is `g ≫ dagger f`,
is `c • 𝟙 z`. -/
theorem homInner_eq_iff {f g : z ⟶ X} {c : ℂ} :
    letI := homInnerProductSpace X hz
    inner ℂ f g = c ↔ g ≫ dagger f = c • 𝟙 z :=
  homPairingOfBijective_eq_iff g (dagger f) c

/-- Post-composition with an arrow in the left argument moves to post-composition with its dagger in
the right argument: `⟪f ≫ a, g⟫ = ⟪f, g ≫ dagger a⟫`. -/
theorem homInner_comp_left {Y : C} (f : z ⟶ X) (g : z ⟶ Y) (a : X ⟶ Y) :
    (letI := homInnerProductSpace Y hz; inner ℂ (f ≫ a) g) =
      (letI := homInnerProductSpace X hz; inner ℂ f (g ≫ dagger a)) :=
  (homInner_eq_iff hz).2 <| by rw [homInner_smul_id, dagger_comp, Category.assoc]

/-- A family in `z ⟶ X` is orthonormal exactly when it consists of isometries with mutually
orthogonal ranges. -/
theorem orthonormal_iff {κ : Type*} {b : κ → (z ⟶ X)} :
    letI := homInnerProductSpace X hz
    Orthonormal ℂ b ↔
      (∀ k, b k ≫ dagger (b k) = 𝟙 z) ∧ Pairwise fun k l ↦ b k ≫ dagger (b l) = 0 := by
  let := homInnerProductSpace X hz
  refine and_congr (forall_congr' fun k ↦ ?_) ⟨fun h k l hkl ↦ ?_, fun h k l hkl ↦ ?_⟩
  · rw [← one_smul ℂ (𝟙 z), ← homInner_eq_iff hz, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_one (K := ℂ), RCLike.ofReal_inj]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg (b k)) two_ne_zero).symm
  · simpa using (homInner_eq_iff hz).1 (h hkl.symm)
  · exact (homInner_eq_iff hz).2 (by simpa using h hkl.symm)

/-- An orthonormal basis of `z ⟶ X` expands arrows: `∑ k, b_k b_k†` acts as the identity on
arrows out of `z`. -/
@[reassoc]
theorem comp_sum_dagger_comp_orthonormalBasis_eq_self {κ : Type*} [Fintype κ]
    (b : letI := homInnerProductSpace X hz; OrthonormalBasis κ ℂ (z ⟶ X)) (f : z ⟶ X) :
    letI := homInnerProductSpace X hz
    f ≫ ∑ k, dagger (b k) ≫ b k = f := by
  let := homInnerProductSpace X hz
  conv_rhs => rw [← b.sum_repr' f]
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← homInner_smul_id_assoc hz, Linear.smul_comp, Category.id_comp]

/-- The projections `∑ k, b_k b_k†` of two orthonormal bases absorb each other. -/
private theorem sum_dagger_comp_comp_sum_dagger_comp_eq_left {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (b : letI := homInnerProductSpace X hz; OrthonormalBasis κ ℂ (z ⟶ X))
    (b' : letI := homInnerProductSpace X hz; OrthonormalBasis κ' ℂ (z ⟶ X)) :
    letI := homInnerProductSpace X hz
    (∑ k, dagger (b k) ≫ b k) ≫ ∑ k, dagger (b' k) ≫ b' k = ∑ k, dagger (b k) ≫ b k := by
  let := homInnerProductSpace X hz
  simp only [Preadditive.sum_comp, Category.assoc,
    comp_sum_dagger_comp_orthonormalBasis_eq_self hz b']

/-- The projection `∑ k, b_k b_k†` of `X` onto its part generated by `z` is the same for all
orthonormal bases `b` of `z ⟶ X`. -/
theorem sum_dagger_comp_orthonormalBasis_eq {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (b : letI := homInnerProductSpace X hz; OrthonormalBasis κ ℂ (z ⟶ X))
    (b' : letI := homInnerProductSpace X hz; OrthonormalBasis κ' ℂ (z ⟶ X)) :
    letI := homInnerProductSpace X hz
    ∑ k, dagger (b k) ≫ b k = ∑ k, dagger (b' k) ≫ b' k := by
  let := homInnerProductSpace X hz
  -- Taking daggers exchanges the two sides of the absorption identity.
  rw [← sum_dagger_comp_comp_sum_dagger_comp_eq_left hz b b', ← dagger_inj]
  simpa using sum_dagger_comp_comp_sum_dagger_comp_eq_left hz b' b

/-- **Every orthonormal basis comes from an orthogonal decomposition.** In a C*-category with
unitary splittings, let `X` have finite-dimensional endomorphism algebra. An orthonormal basis `b`
of `z ⟶ X` is completed by isometries out of objects with scalar endomorphisms, none of them
isomorphic to `z`, to an orthogonal sum decomposition of `X`: the arrows `b k` are the isometries
of the copies of `z` in this decomposition. For an orthonormal family which need not be a basis,
combine `TauCeti.CStarCategory.orthonormal_iff` and
`TauCeti.CStarCategory.exists_isOrthogonalSum_sumRec`. -/
theorem exists_isOrthogonalSum_orthonormalBasis [HasUnitarySplittings C]
    [FiniteDimensional ℂ (X ⟶ X)] {κ : Type*} [Fintype κ]
    (b : letI := homInnerProductSpace X hz; OrthonormalBasis κ ℂ (z ⟶ X)) :
    letI := homInnerProductSpace X hz
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → C) (v : ∀ i, s i ⟶ X),
      (∀ i, Function.Bijective (algebraMap ℂ (End (s i)))) ∧ (∀ i, IsEmpty (z ≅ s i)) ∧
        IsOrthogonalSum (s := Sum.elim (fun _ ↦ z) s) (Sum.rec b v) := by
  let := homInnerProductSpace X hz
  obtain ⟨hb, hbo⟩ := (orthonormal_iff hz).1 b.orthonormal
  obtain ⟨ι, _, s, v, hs, hv⟩ := exists_isOrthogonalSum_sumRec hb hbo
  refine ⟨ι, inferInstance, s, v, hs, fun i ↦ ⟨fun e ↦ ?_⟩, hv⟩
  -- A copy of `z` among the `s i` would give an arrow `z ⟶ X` orthogonal to the basis `b`.
  have h0 : e.hom ≫ v i = 0 := by
    rw [← comp_sum_dagger_comp_orthonormalBasis_eq_self hz b (e.hom ≫ v i), Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h : v i ≫ dagger (b k) = 0 := hv.comp_dagger_of_ne (i := .inr i) (j := .inl k) (by simp)
    rw [Category.assoc, reassoc_of% h, zero_comp, comp_zero]
  refine (End.bijective_algebraMap_iff.1 (hs i)).2 ((IsZero.iff_id_eq_zero _).2 ?_)
  have hi : v i ≫ dagger (v i) = 𝟙 (s i) := hv.comp_dagger_self (.inr i)
  rw [← hi, ← cancel_epi e.hom, reassoc_of% h0, zero_comp, comp_zero]

end CStarCategory

namespace IsOrthogonalSum

open CStarCategory

variable {ι : Type*} [Fintype ι] {s : ι → C} {v : ∀ i, s i ⟶ X} (h : IsOrthogonalSum v)
  (hs : ∀ i, Function.Surjective (algebraMap ℂ (End (s i))))

include h in
/-- The isometries of the copies of `z` in an orthogonal decomposition, transported to `z` along
unitaries, are orthonormal. -/
theorem orthonormal_comp {κ : Type*} {k : κ → ι} (hk : Function.Injective k)
    {u : ∀ j, z ⟶ s (k j)} (hu : ∀ j, IsUnitary (u j)) :
    letI := homInnerProductSpace X hz
    Orthonormal ℂ fun j ↦ u j ≫ v (k j) := by
  refine (orthonormal_iff hz).2 ⟨fun j ↦ ?_, fun j l hjl ↦ ?_⟩
  · simp [h.comp_dagger_self_assoc (k j), hu j]
  · simp [h.comp_dagger_of_ne_assoc (hk.ne hjl)]

/-- **The orthonormal basis given by the copies of `z`.** Let `X` be the orthogonal sum of objects
`s i` with scalar endomorphisms, along isometries `v i`. For any unitaries `u i : z ⟶ s i`, one for
each summand isomorphic to `z`, the arrows `u i ≫ v i` form an orthonormal basis of `z ⟶ X`. -/
def homOrthonormalBasis [Fintype {i // Nonempty (z ≅ s i)}]
    {u : ∀ i : {i // Nonempty (z ≅ s i)}, z ⟶ s i}
    (hu : ∀ i, IsUnitary (u i)) :
    letI := homInnerProductSpace X hz
    OrthonormalBasis {i // Nonempty (z ≅ s i)} ℂ (z ⟶ X) :=
  letI := homInnerProductSpace X hz
  .mk (h.orthonormal_comp hz Subtype.val_injective hu) fun f _ ↦ by
    rw [← Category.comp_id f, ← h.sum_dagger_comp, Preadditive.comp_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : Nonempty (z ≅ s i)
    · -- The component of `f` at a copy of `z` is a multiple of the chosen unitary.
      obtain ⟨c, hc⟩ := End.exists_smul_id_eq_of_surjective hz.2
        (f ≫ dagger (v i) ≫ dagger (u ⟨i, hi⟩))
      have hf : f ≫ dagger (v i) ≫ v i = c • (u ⟨i, hi⟩ ≫ v i) := by
        rw [← Category.id_comp (u ⟨i, hi⟩ ≫ v i), ← Linear.smul_comp, hc]
        simp [(hu ⟨i, hi⟩).dagger_hom_id_assoc]
      rw [hf]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · -- There are no nonzero arrows from `z` to the other summands.
      have h0 : f ≫ dagger (v i) = 0 := by
        by_contra hne
        have := isIso_of_surjective_algebraMap_of_ne_zero hz.2 (hs i) hne
        exact hi ⟨asIso (f ≫ dagger (v i))⟩
      rw [reassoc_of% h0, zero_comp]
      exact Submodule.zero_mem _

/-- The orthonormal basis given by the copies of `z` consists of the arrows `u i ≫ v i`. -/
@[simp] theorem homOrthonormalBasis_apply [Fintype {i // Nonempty (z ≅ s i)}]
    {u : ∀ i : {i // Nonempty (z ≅ s i)}, z ⟶ s i}
    (hu : ∀ i, IsUnitary (u i)) (i : {i // Nonempty (z ≅ s i)}) :
    letI := homInnerProductSpace X hz
    h.homOrthonormalBasis hz hs hu i = u i ≫ v i := by
  let := homInnerProductSpace X hz
  exact congrFun (OrthonormalBasis.coe_mk _ _) i

include h hs hz in
/-- The dimension of `z ⟶ X` is the number of summands isomorphic to `z` in an orthogonal
decomposition of `X` into objects with scalar endomorphisms. -/
theorem finrank_hom : Module.finrank ℂ (z ⟶ X) = Nat.card {i // Nonempty (z ≅ s i)} := by
  classical
  let := homInnerProductSpace X hz
  choose u hu using fun i : {i // Nonempty (z ≅ s i)} ↦ i.property.some.exists_isUnitary
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis (h.homOrthonormalBasis hz hs hu).toBasis

include h in
/-- **Orthonormal bases assemble to an orthogonal decomposition.** Let `X` be the orthogonal sum of
objects `s i`, each isomorphic to a member of a finite family `t` of objects with scalar
endomorphisms and no nonzero arrows between distinct members. The arrows of any orthonormal bases
`b k` of the spaces `t k ⟶ X` exhibit `X` as the orthogonal sum of copies of the `t k`. -/
theorem isOrthogonalSum_orthonormalBasis {κ : Type*} [Fintype κ] {t : κ → C}
    (ht : ∀ k, Function.Bijective (algebraMap ℂ (End (t k)))) (o : HomOrthogonal t)
    (hst : ∀ i, ∃ k, Nonempty (t k ≅ s i)) {n : κ → Type*} [∀ k, Fintype (n k)]
    (b : ∀ k, letI := homInnerProductSpace X (ht k); OrthonormalBasis (n k) ℂ (t k ⟶ X)) :
    letI := fun k ↦ homInnerProductSpace X (ht k)
    IsOrthogonalSum (s := fun p : Σ k, n k ↦ t p.1) fun p ↦ b p.1 p.2 := by
  let := fun k ↦ homInnerProductSpace X (ht k)
  have hb (k : κ) := (orthonormal_iff (ht k)).1 (b k).orthonormal
  refine ⟨fun p ↦ (hb p.1).1 p.2, ?_, ?_⟩
  · rintro ⟨k, i⟩ ⟨l, j⟩ hij
    by_cases hkl : k = l
    · subst hkl
      exact (hb k).2 fun h ↦ hij (congrArg (Sigma.mk k) h)
    · exact o.eq_zero hkl _
  · rw [Fintype.sum_sigma]
    -- The sum of the projections acts as the identity on arrows out of each `t k`.
    have ht' (k : κ) (f : t k ⟶ X) : f ≫ ∑ l, ∑ j, dagger (b l j) ≫ b l j = f := by
      rw [Preadditive.comp_sum, Finset.sum_eq_single k (fun l _ hl ↦ ?_) (by simp),
        comp_sum_dagger_comp_orthonormalBasis_eq_self (ht k) (b k)]
      simp [Preadditive.comp_sum, reassoc_of% o.eq_zero hl.symm (f ≫ dagger (b l _))]
    have hv (i : ι) : v i ≫ ∑ l, ∑ j, dagger (b l j) ≫ b l j = v i := by
      obtain ⟨k, ⟨e⟩⟩ := hst i
      rw [← cancel_epi e.hom, ← Category.assoc, ht']
    rw [← Category.id_comp (∑ l, _), ← h.sum_dagger_comp, Preadditive.sum_comp]
    simp only [Category.assoc, hv]

end IsOrthogonalSum

end TauCeti
