/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Order

/-!
# Projection cancellation

A star ring `R` has *projection cancellation* when matrix projections `p`, `q` and `r` over `R`
with `p ⊕ r ∼ q ⊕ r` (Murray–von Neumann equivalence of the block sums, of possibly different
sizes) satisfy `p ∼ q`. This is exactly cancellativity of the projection monoid `V(R)`, and
exactly injectivity of the class map `V(R) → K₀(R)`; under it, two matrix projections have the
same class in `K₀(R)` if and only if they are equivalent. Over a unital star ring it suffices to
cancel identity matrices `r = 1ₖ`, since `r ⊕ (1 - r) ∼ 1ₖ`.

Cancellation is not automatic: for a Cuntz pair in `O₂`, `1 ⊕ 1 ∼ 1 = 1 ⊕ 0` while `1 ≁ 0`. Over
`ℝ` or `ℂ` (any `RCLike` field) it holds (`TauCeti.hasProjectionCancellation_rclike` in
`TauCeti.Analysis.Matrix.ProjectionCancellation`), since matrix projections there are equivalent
exactly when they have the same rank, and rank is additive on block sums.

## Main definitions

* `TauCeti.HasProjectionCancellation R`: projection cancellation for the star ring `R`.

## Main statements

* `Matrix.IsMurrayVonNeumannEquivalent.fromBlocks_right_cancel`: if `V(R)` is cancellative, then
  `p ⊕ r ∼ q ⊕ r` implies `p ∼ q` for matrix projections indexed by arbitrary finite types.
* `TauCeti.hasProjectionCancellation_iff_isCancelAdd`: projection cancellation is cancellativity
  of `V(R)`.
* `TauCeti.hasProjectionCancellation_iff_grothendieckAddGroupOf_injective`: projection
  cancellation is injectivity of the class map `V(R) → K₀(R)`.
* `TauCeti.ProjectionKZero.of_mk_eq_of_mk_iff_of_hasProjectionCancellation`: under projection
  cancellation, `[p] = [q]` in `K₀(R)` exactly when `p ∼ q`.
* `TauCeti.ProjectionKZero.map_injective`: into a star ring with projection cancellation, a
  homomorphism that is injective on `V(R)` is injective on `K₀(R)`.
* `TauCeti.HasProjectionCancellation.of_injective_of_mul_mem_range`: projection cancellation passes
  to ideals.
* `TauCeti.hasProjectionCancellation_iff_one`: over a unital star ring, cancelling identity
  matrices suffices.
* `TauCeti.ProjectionKZero.mem_scale_of_add_mem_scale`: under projection cancellation the scale is
  hereditary in the positive cone.
* `TauCeti.ProjectionKZero.map_orderUnit_eq_orderUnit_iff`: into a unital star ring with projection
  cancellation, a homomorphism is unital exactly when it preserves `[1]`.
* `TauCeti.ProjectionKZero.exists_mul_star_eq_of_sum_mem_scale`: under projection cancellation, if a
  sum of classes of projections of `R` lies in the scale, then the projections are equivalent to
  pairwise orthogonal ones.
* `TauCeti.ProjectionKZero.exists_star_mul_self_eq_of_map_of_mk_eq` and
  `TauCeti.ProjectionKZero.exists_star_mul_self_eq_one_sub_of_map_orderUnit_eq`: under projection
  cancellation, homomorphisms that agree on `[p]`, or on `[1]`, have equivalent values at `p`, or
  equivalent complements of their values at `1`.

## References

* M. Rørdam, Part I of Rørdam–Størmer, *Classification of Nuclear C⋆-Algebras. Entropy in
  Operator Algebras*, Encyclopaedia of Mathematical Sciences 126, Springer (2002), Section 1.3.
-/

public section

open Matrix Algebra

namespace TauCeti

variable (R : Type*) [NonUnitalSemiring R] [StarRing R]

/-- A star ring `R` has **projection cancellation** when matrix projections `p`, `q`, `r` over
`R` with `p ⊕ r ∼ q ⊕ r` satisfy `p ∼ q`, where `∼` is Murray–von Neumann equivalence of matrix
projections of possibly different sizes. -/
def HasProjectionCancellation : Prop :=
  ∀ ⦃k l j : ℕ⦄ (p : Matrix (Fin k) (Fin k) R) (q : Matrix (Fin l) (Fin l) R)
    (r : Matrix (Fin j) (Fin j) R),
    IsMurrayVonNeumannEquivalent (fromBlocks p 0 0 r) (fromBlocks q 0 0 r) →
      IsMurrayVonNeumannEquivalent p q

variable {R} {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]

/-- `HasProjectionCancellation R` holds exactly when `p ⊕ r ∼ q ⊕ r` implies `p ∼ q` for all
matrix projections `p`, `q`, `r` over `R` indexed by `Fin k`, `Fin l` and `Fin j`. -/
theorem hasProjectionCancellation_iff :
    HasProjectionCancellation R ↔
      ∀ ⦃k l j : ℕ⦄ (p : Matrix (Fin k) (Fin k) R) (q : Matrix (Fin l) (Fin l) R)
        (r : Matrix (Fin j) (Fin j) R),
        IsMurrayVonNeumannEquivalent (fromBlocks p 0 0 r) (fromBlocks q 0 0 r) →
          IsMurrayVonNeumannEquivalent p q :=
  Iff.rfl

/-- If `p ⊕ r ∼ q ⊕ r`, then `p`, `q` and `r` are projections and `[p] + [r] = [q] + [r]` in
`V(R)`. -/
theorem ProjectionMonoid.exists_mk_add_mk_eq_mk_add_mk_of_isMurrayVonNeumannEquivalent
    {p : Matrix m m R} {q : Matrix n n R} {r : Matrix l l R}
    (hpqr : IsMurrayVonNeumannEquivalent (fromBlocks p 0 0 r) (fromBlocks q 0 0 r)) :
    ∃ (hp : IsStarProjection p) (hq : IsStarProjection q) (hr : IsStarProjection r),
      mk p hp + mk r hr = mk q hq + mk r hr := by
  obtain ⟨hp, hr⟩ := isStarProjection_fromBlocks_zero₁₂_zero₂₁_iff.1 hpqr.isStarProjection_left
  have hq := (isStarProjection_fromBlocks_zero₁₂_zero₂₁_iff.1 hpqr.isStarProjection_right).1
  refine ⟨hp, hq, hr, ?_⟩
  rw [← mk_fromBlocks, ← mk_fromBlocks]
  exact mk_eq_mk hpqr

/-- If `V(R)` is cancellative, then `p ⊕ r ∼ q ⊕ r` implies `p ∼ q` for matrix projections indexed
by arbitrary finite types. -/
theorem _root_.Matrix.IsMurrayVonNeumannEquivalent.fromBlocks_right_cancel
    [IsCancelAdd (ProjectionMonoid R)] {p : Matrix m m R} {q : Matrix n n R} {r : Matrix l l R}
    (hpqr : IsMurrayVonNeumannEquivalent (fromBlocks p 0 0 r) (fromBlocks q 0 0 r)) :
    IsMurrayVonNeumannEquivalent p q := by
  obtain ⟨hp, hq, _, e⟩ :=
    ProjectionMonoid.exists_mk_add_mk_eq_mk_add_mk_of_isMurrayVonNeumannEquivalent hpqr
  exact (ProjectionMonoid.mk_eq_mk_iff hp hq).1 (add_right_cancel e)

/-- **Projection cancellation is cancellativity of `V(R)`.** -/
theorem hasProjectionCancellation_iff_isCancelAdd :
    HasProjectionCancellation R ↔ IsCancelAdd (ProjectionMonoid R) := by
  refine ⟨fun h ↦ ?_, fun _ _ _ _ _ _ _ ↦ IsMurrayVonNeumannEquivalent.fromBlocks_right_cancel⟩
  have : IsRightCancelAdd (ProjectionMonoid R) := ⟨fun z x y hxy ↦ by
    induction x using ProjectionMonoid.ind with | mk _ p hp => ?_
    induction y using ProjectionMonoid.ind with | mk _ q hq => ?_
    induction z using ProjectionMonoid.ind with | mk _ r hr => ?_
    simp only at hxy
    rw [← ProjectionMonoid.mk_fromBlocks, ← ProjectionMonoid.mk_fromBlocks,
      ProjectionMonoid.mk_eq_mk_iff] at hxy
    exact ProjectionMonoid.mk_eq_mk (h p q r hxy)⟩
  exact AddCommMagma.IsRightCancelAdd.toIsCancelAdd _

/-- **Projection cancellation is injectivity of the class map `V(R) → K₀(R)`.** -/
theorem hasProjectionCancellation_iff_grothendieckAddGroupOf_injective :
    HasProjectionCancellation R ↔
      Function.Injective (GrothendieckAddGroup.of : ProjectionMonoid R →+ ProjectionKZero R) := by
  rw [hasProjectionCancellation_iff_isCancelAdd]
  refine ⟨fun _ ↦ GrothendieckAddGroup.of_injective, fun h ↦ ?_⟩
  have : IsRightCancelAdd (ProjectionMonoid R) := ⟨fun z x y hxy ↦ h (by
    simpa using congrArg (GrothendieckAddGroup.of : ProjectionMonoid R →+ ProjectionKZero R) hxy)⟩
  exact AddCommMagma.IsRightCancelAdd.toIsCancelAdd _

namespace HasProjectionCancellation

/-- Under projection cancellation, `p ⊕ r ∼ q ⊕ r` implies `p ∼ q` for matrix projections indexed
by arbitrary finite types. -/
theorem isMurrayVonNeumannEquivalent (h : HasProjectionCancellation R) {p : Matrix m m R}
    {q : Matrix n n R} {r : Matrix l l R}
    (hpqr : IsMurrayVonNeumannEquivalent (fromBlocks p 0 0 r) (fromBlocks q 0 0 r)) :
    IsMurrayVonNeumannEquivalent p q :=
  have := hasProjectionCancellation_iff_isCancelAdd.1 h
  hpqr.fromBlocks_right_cancel

/-- Projection cancellation passes to ideals: if `f : R → S` is an injective star ring homomorphism
whose range is a left ideal of `S`, and `S` has projection cancellation, then so does `R`. -/
theorem of_injective_of_mul_mem_range {S : Type*} [NonUnitalSemiring S] [StarRing S]
    (h : HasProjectionCancellation S) {f : R →⋆ₙ+* S} (hf : Function.Injective f)
    (hr : ∀ s r, s * f r ∈ Set.range f) : HasProjectionCancellation R := fun _ _ _ p q r hpqr ↦ by
  have hpqr' := hpqr.map f
  simp only [fromBlocks_map, Matrix.map_zero _ (map_zero f)] at hpqr'
  exact (h.isMurrayVonNeumannEquivalent hpqr').of_map hf hr

end HasProjectionCancellation

/-- Under projection cancellation, matrix projections have the same class in `K₀(R)` exactly
when they are Murray–von Neumann equivalent. -/
theorem ProjectionKZero.of_mk_eq_of_mk_iff_of_hasProjectionCancellation
    (h : HasProjectionCancellation R) {p : Matrix m m R} {q : Matrix n n R}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (GrothendieckAddGroup.of (ProjectionMonoid.mk p hp) : ProjectionKZero R) =
        GrothendieckAddGroup.of (ProjectionMonoid.mk q hq) ↔
      IsMurrayVonNeumannEquivalent p q := by
  rw [(hasProjectionCancellation_iff_grothendieckAddGroupOf_injective.1 h).eq_iff,
    ProjectionMonoid.mk_eq_mk_iff]

/-- If `S` has projection cancellation, then a star homomorphism `R → S` that is injective on
classes of matrix projections induces an injective homomorphism `K₀(R) → K₀(S)`. -/
theorem ProjectionKZero.map_injective {S : Type*} [NonUnitalSemiring S] [StarRing S]
    (h : HasProjectionCancellation S) {f : R →⋆ₙ+* S}
    (hf : Function.Injective (ProjectionMonoid.map f)) : Function.Injective (map f) := by
  have hmap : map f = GrothendieckAddGroup.map (ProjectionMonoid.map f) :=
    GrothendieckAddGroup.addHom_ext fun x ↦ by rw [map_of, GrothendieckAddGroup.map_of]
  rw [hmap]
  exact GrothendieckAddGroup.map_injective
    (hasProjectionCancellation_iff_grothendieckAddGroupOf_injective.1 h) hf

/-- **Cancelling identity matrices suffices.** A unital star ring has projection cancellation
exactly when `p ⊕ 1ⱼ ∼ q ⊕ 1ⱼ` implies `p ∼ q` for all matrix projections `p`, `q` and all
sizes `j` of the identity matrix `1ⱼ`. -/
theorem hasProjectionCancellation_iff_one {A : Type*} [Ring A] [StarRing A] :
    HasProjectionCancellation A ↔
      ∀ ⦃k l j : ℕ⦄ (p : Matrix (Fin k) (Fin k) A) (q : Matrix (Fin l) (Fin l) A),
        IsMurrayVonNeumannEquivalent (fromBlocks p 0 0 (1 : Matrix (Fin j) (Fin j) A))
          (fromBlocks q 0 0 (1 : Matrix (Fin j) (Fin j) A)) →
        IsMurrayVonNeumannEquivalent p q := by
  refine ⟨fun h _ _ _ p q ↦ h p q 1, fun h k l j p q r hpqr ↦ ?_⟩
  -- `p ⊕ r ∼ q ⊕ r` gives `[p] = [q]` in `K₀(A)`, hence `p ⊕ 1ⱼ' ∼ q ⊕ 1ⱼ'` for some `j'`.
  obtain ⟨hp, hq, -⟩ :=
    ProjectionMonoid.exists_mk_add_mk_eq_mk_add_mk_of_isMurrayVonNeumannEquivalent hpqr
  obtain ⟨_, h'⟩ := (ProjectionKZero.of_mk_eq_of_mk_iff_exists_one hp hq).1
    ((ProjectionKZero.of_mk_eq_of_mk_iff hp hq).2 ⟨j, r, hpqr⟩)
  exact h p q h'

namespace ProjectionKZero

/-- **The scale is hereditary.** Under projection cancellation, if a sum of two elements of the
positive cone `K₀(R)⁺` is the class of a projection of `R`, then so is each summand. -/
theorem mem_scale_of_add_mem_scale (h : HasProjectionCancellation R) {x y : ProjectionKZero R}
    (hx : x ∈ positiveCone R) (hy : y ∈ positiveCone R) (hxy : x + y ∈ scale R) : x ∈ scale R := by
  obtain ⟨k, p, hp, rfl⟩ := mem_positiveCone_iff_exists_mk.1 hx
  obtain ⟨l, q, hq, rfl⟩ := mem_positiveCone_iff_exists_mk.1 hy
  obtain ⟨r, hr, hrpq⟩ := mem_scale_iff.1 hxy
  rw [← map_add, ← ProjectionMonoid.mk_fromBlocks,
    of_mk_eq_of_mk_iff_of_hasProjectionCancellation h] at hrpq
  -- A partial isometry `v` from `r` to `p ⊕ q` restricts to one from a subprojection of `r` to `p`.
  obtain ⟨v, -, hv, hvv⟩ := hrpq.exists_mul_conjTranspose_mul_self_eq
  have hvp : v.toRows₁ * v.toRows₁ᴴ = p := by
    ext i j
    simpa [Matrix.mul_apply] using congr_fun₂ hv (Sum.inl i) (Sum.inl j)
  have hpv : p * v.toRows₁ = v.toRows₁ := by
    simpa only [hv, Matrix.toRows₁_fromBlocks_mul, Matrix.zero_mul, add_zero] using
      congrArg Matrix.toRows₁ hvv
  have hequiv := isMurrayVonNeumannEquivalent_of_mul_conjTranspose_mul_self_eq
    (v := v.toRows₁) (by rw [hvp, hpv])
  refine mem_scale_iff.2 ⟨_, hequiv.isStarProjection_left, congrArg _ ?_⟩
  rw [ProjectionMonoid.mk_eq_mk_iff]
  rwa [hvp] at hequiv

/-- For a star ring homomorphism `f : A → B` of unital star rings, not necessarily preserving the
unit, `[1 - f 1] = [1] - K₀(f) [1]` in `K₀(B)`. -/
theorem of_mk_one_sub_map_one {A B : Type*} [Semiring A] [StarRing A] [Ring B] [StarRing B]
    (f : A →⋆ₙ+* B) :
    GrothendieckAddGroup.of (ProjectionMonoid.mk (1 - (1 : Matrix (Fin 1) (Fin 1) A).map f)
      ((IsStarProjection.one _).matrix_map f).one_sub) = orderUnit B - map f (orderUnit A) := by
  rw [orderUnit_def, orderUnit_def, map_of_mk,
    ← ProjectionMonoid.mk_add_mk_one_sub ((IsStarProjection.one _).matrix_map f), map_add,
    add_sub_cancel_left]

/-- **Unitality is detected on `K₀`.** Let `f : A → B` be a star ring homomorphism of unital star
rings, not necessarily preserving the unit, and let `B` have projection cancellation. Then
`K₀(f)` sends `[1]` to `[1]` exactly when `f 1 = 1`. -/
theorem map_orderUnit_eq_orderUnit_iff {A B : Type*} [Semiring A] [StarRing A] [Ring B]
    [StarRing B] (h : HasProjectionCancellation B) (f : A →⋆ₙ+* B) :
    map f (orderUnit A) = orderUnit B ↔ f 1 = 1 := by
  refine ⟨fun hf ↦ ?_, map_orderUnit f⟩
  -- The class `[1 - f 1]` vanishes, so `1 - f 1 = 0` by cancellation.
  have h0 := of_mk_one_sub_map_one f
  rw [hf, sub_self, map_eq_zero_iff _
    (hasProjectionCancellation_iff_grothendieckAddGroupOf_injective.1 h),
    ProjectionMonoid.mk_eq_zero_iff, sub_eq_zero] at h0
  simpa using (congr_fun₂ h0 0 0).symm

/-- **Realizing a sum of projections.** Let `R` have projection cancellation, and let `q a` be
finitely many projections of `R`. If the sum of their classes lies in the scale of `K₀(R)`, then
`R` contains partial isometries `w a` with final projections `q a` and pairwise orthogonal initial
projections. -/
theorem exists_mul_star_eq_of_sum_mem_scale (h : HasProjectionCancellation R) {κ : Type*}
    [Fintype κ] {q : κ → R} (hq : ∀ a, IsStarProjection (q a))
    (hs : ∑ a, GrothendieckAddGroup.of (ProjectionMonoid.mk
      (Matrix.single (0 : Fin 1) (0 : Fin 1) (q a)) (isStarProjection_single_iff.2 (hq a))) ∈
        scale R) :
    ∃ w : κ → R, (∀ a, w a * star (w a) = q a) ∧ (∀ a b, a ≠ b → w a * star (w b) = 0) ∧
      ∀ a, q a * w a = w a := by
  classical
  obtain ⟨P, hP, hPs⟩ := mem_scale_iff.1 hs
  rw [← map_sum, ← ProjectionMonoid.mk_diagonal hq,
    of_mk_eq_of_mk_iff_of_hasProjectionCancellation h] at hPs
  obtain ⟨v, -, hvq, hv⟩ := hPs.exists_mul_conjTranspose_mul_self_eq
  have hvv (a b : κ) : v a 0 * star (v b 0) = diagonal q a b := by
    rw [← hvq]
    simp [Matrix.mul_apply]
  refine ⟨fun a ↦ v a 0, fun a ↦ by rw [hvv, diagonal_apply_eq],
    fun a b hab ↦ by rw [hvv, diagonal_apply_ne _ hab], fun a ↦ ?_⟩
  have hva := congr_fun₂ hv a 0
  rwa [hvq, diagonal_mul] at hva

/-- Under projection cancellation, if two star homomorphisms send the class of a projection `p` to
the same class, then the images of `p` are equivalent. -/
theorem exists_star_mul_self_eq_of_map_of_mk_eq {A : Type*} [NonUnitalSemiring A] [StarRing A]
    (h : HasProjectionCancellation R) {f g : A →⋆ₙ+* R} {p : A}
    (hp : IsStarProjection (Matrix.single (0 : Fin 1) (0 : Fin 1) p))
    (hfg : map f (GrothendieckAddGroup.of (ProjectionMonoid.mk _ hp)) =
      map g (GrothendieckAddGroup.of (ProjectionMonoid.mk _ hp))) :
    ∃ v : R, star v * v = f p ∧ v * star v = g p := by
  rw [map_of_mk, map_of_mk, of_mk_eq_of_mk_iff_of_hasProjectionCancellation h, Matrix.map_single,
    Matrix.map_single, isMurrayVonNeumannEquivalent_single_iff] at hfg
  obtain ⟨v, -, hv⟩ := hfg
  exact ⟨v, hv⟩

/-- Under projection cancellation, if two star homomorphisms `f` and `g` of unital star rings send
`[1]` to the same class, then `1 - f 1` and `1 - g 1` are equivalent. -/
theorem exists_star_mul_self_eq_one_sub_of_map_orderUnit_eq {A B : Type*} [Semiring A] [StarRing A]
    [Ring B] [StarRing B] (h : HasProjectionCancellation B) {f g : A →⋆ₙ+* B}
    (hfg : map f (orderUnit A) = map g (orderUnit A)) :
    ∃ w : B, star w * w = 1 - f 1 ∧ w * star w = 1 - g 1 := by
  have hs (f : A →⋆ₙ+* B) : 1 - (1 : Matrix (Fin 1) (Fin 1) A).map f =
      Matrix.single 0 0 (1 - f 1) := by
    rw [eq_single_of_subsingleton (1 - _) 0 0, Matrix.sub_apply, Matrix.map_apply,
      Matrix.one_apply_eq, Matrix.one_apply_eq]
  have hw := (of_mk_eq_of_mk_iff_of_hasProjectionCancellation h _ _).1
    ((of_mk_one_sub_map_one f).trans (hfg ▸ (of_mk_one_sub_map_one g).symm))
  rw [hs, hs, isMurrayVonNeumannEquivalent_single_iff] at hw
  obtain ⟨w, -, hw⟩ := hw
  exact ⟨w, hw⟩

end ProjectionKZero

/-- The zero ring has projection cancellation: `V(R)` has a single element. -/
theorem hasProjectionCancellation_of_subsingleton [Subsingleton R] :
    HasProjectionCancellation R :=
  hasProjectionCancellation_iff_isCancelAdd.2
    { add_left_cancel _ _ _ _ := Subsingleton.elim _ _
      add_right_cancel _ _ _ _ := Subsingleton.elim _ _ }

end TauCeti
