/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Abelian
public import TauCeti.Algebra.Homology.EulerCharacteristic.GradedDimension
public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.Algebra.Module.GradedModule.Quotient

/-!
# Idempotent graded dimensions of graded modules

Let `A` be a `k`-algebra with homogeneous pieces `𝒜 : ℤ → Submodule k A`, and let `e ∈ 𝒜 0` be
an idempotent of degree zero. For a graded `A`-module `M`, a morphism restricts degreewise to the
subspaces `e • Mₚ`. These restrictions preserve exactness, and hence the Laurent-polynomial-valued
graded dimension

```text
gdim_e(M) = ∑ₚ dim_k(e • Mₚ) qᵖ
```

is additive on short exact sequences of finite-dimensional graded modules. Shifting the grading
by `n` multiplies this dimension by `qⁿ`.

More generally, for `e` homogeneous of any degree `s`, idempotent or not, `e • M` is a homogeneous
submodule of `M`, and `e • Mₚ` is its piece of degree `p + s` for the inherited grading.

## Main definitions

* `TauCeti.GradedModuleCat.smulPieceMap e f p`: the restriction `e • Mₚ ⟶ e • Nₚ` of a morphism of
  graded modules.
* `TauCeti.GradedModuleCat.smulGrading`: the grading of `e • M` inherited from `M`, for homogeneous
  `e`.
* `TauCeti.GradedModuleCat.smulGradedDimension e M`: the graded dimension
  `∑ₚ dim_k(e • Mₚ) qᵖ`.

## Main results

* `TauCeti.GradedModuleCat.exact_smulPieceMap`: restriction to `e • Mₚ` preserves exactness when
  `e` is an idempotent of degree zero.
* `TauCeti.GradedModuleCat.isHomogeneous_smul_top`: for homogeneous `e`, `e • M` is a homogeneous
  submodule.
* `TauCeti.GradedModuleCat.mem_smulGrading_piece_iff`: the degree-`p` elements of `e • M` are those
  of degree `p` in `M`.
* `TauCeti.GradedModuleCat.map_subtype_smulGrading_piece`: for `e` of degree `s`, the
  degree-`(p + s)` piece of `e • M` is `e • Mₚ`.
* `TauCeti.GradedModuleCat.smulGradedDimension_eq_T_mul_gradedDimension`: for `e` of degree `s`,
  `gdim_e(M)` is `q^(-s)` times the graded dimension of `e • M` with its inherited grading.
* `TauCeti.GradedModuleCat.smulGradedDimension_regular_ne_zero`: every nonzero element has
  nonzero graded dimension on the regular module.
* `TauCeti.GradedModuleCat.smulGradedDimension_shortExact`: `gdim_e` is additive on short exact
  sequences.
* `TauCeti.GradedModuleCat.smulGradedDimension_shiftObj`: `gdim_e(M{n}) = qⁿ gdim_e(M)`.
* `TauCeti.GradedModuleCat.laurentEval_one_smulGradedDimension`: at `q = 1`, `gdim_e(M)` is the
  dimension of `e • M`.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3, for graded modules
  and their degree shifts.
* Z. Dancso and A. Licata, "Koszul algebras and flow lattices", Section 2.2, for graded dimensions.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory LaurentPolynomial
open scoped Pointwise

universe v uk uA

/-! ### The subspaces `e • Mₚ` -/

section SMulPiece

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} (e : A) {M N P : GradedModuleCat.{v} 𝒜}

/-- A morphism of graded modules restricts to the subspaces `e • Mₚ ⟶ e • Nₚ`. -/
def smulPieceMap (f : M ⟶ N) (p : ℤ) :
    ↥(e • M.grading.piece p) →ₗ[k] ↥(e • N.grading.piece p) :=
  (f.hom.restrictScalars k).restrict fun x hx => by
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨f.hom y, map_mem f hy, (map_smul f.hom e y).symm⟩

@[simp]
theorem coe_smulPieceMap_apply (f : M ⟶ N) (p : ℤ) (x : ↥(e • M.grading.piece p)) :
    (smulPieceMap e f p x : N) = f.hom x :=
  (rfl)

@[simp]
theorem smulPieceMap_id (M : GradedModuleCat.{v} 𝒜) (p : ℤ) :
    smulPieceMap e (𝟙 M) p = LinearMap.id :=
  (rfl)

@[simp]
theorem smulPieceMap_comp (f : M ⟶ N) (g : N ⟶ P) (p : ℤ) :
    smulPieceMap e (f ≫ g) p = smulPieceMap e g p ∘ₗ smulPieceMap e f p :=
  (rfl)

variable {e}

/-- Restriction to `e • Mₚ` preserves injectivity. -/
theorem smulPieceMap_injective {f : M ⟶ N} (hf : Function.Injective f.hom) (p : ℤ) :
    Function.Injective (smulPieceMap e f p) := fun _ _ hxy =>
  Subtype.ext (hf (congrArg Subtype.val hxy))

/-- Restriction to `e • Mₚ` preserves surjectivity: a preimage can be chosen of degree `p`. -/
theorem smulPieceMap_surjective {g : N ⟶ P} (hg : Function.Surjective g.hom) (p : ℤ) :
    Function.Surjective (smulPieceMap e g p) := by
  rintro ⟨z, hz⟩
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
  obtain ⟨x, rfl⟩ := hg y
  -- The degree-`p` component of `x` maps to the degree-`p` component of `g x`, which is `g x`.
  have hxp : g.hom (DirectSum.decompose N.grading.piece x p : N) = g.hom x := by
    rw [g.isHomogeneous.map_decompose, add_zero, DirectSum.decompose_of_mem_same _ hy]
  refine ⟨⟨e • (DirectSum.decompose N.grading.piece x p : N),
    Submodule.smul_mem_pointwise_smul _ _ _ (DirectSum.decompose N.grading.piece x p).property⟩, ?_⟩
  ext
  simp [hxp]

/-- An element of degree zero carries `Mₚ` into itself. -/
theorem smul_grading_piece_le (he₀ : e ∈ 𝒜 0) (M : GradedModuleCat.{v} 𝒜) (p : ℤ) :
    e • M.grading.piece p ≤ M.grading.piece p := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  simpa using SetLike.GradedSMul.smul_mem (B := M.grading.piece) he₀ hy

/-- For an idempotent `e` of degree zero, `e • Mₚ` consists of the elements of `Mₚ` fixed by
`e`. -/
theorem mem_smul_grading_piece_iff (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0)
    {M : GradedModuleCat.{v} 𝒜} {p : ℤ} {x : M} :
    x ∈ e • M.grading.piece p ↔ x ∈ M.grading.piece p ∧ e • x = x := by
  refine ⟨fun hx => ⟨smul_grading_piece_le he₀ M p hx, ?_⟩,
    fun ⟨hx, hex⟩ => hex ▸ Submodule.smul_mem_pointwise_smul _ _ _ hx⟩
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  rw [smul_smul, he.eq]

/-- **Restriction to `e • Mₚ` preserves exactness** when `e` is an idempotent of degree zero. -/
theorem exact_smulPieceMap (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0) {f : M ⟶ N} {g : N ⟶ P}
    (hfg : Function.Exact f.hom g.hom) (p : ℤ) :
    Function.Exact (smulPieceMap e f p) (smulPieceMap e g p) := by
  rintro ⟨z, hz⟩
  constructor
  · intro hgz
    obtain ⟨w, hw⟩ := (hfg z).1 (congrArg Subtype.val hgz)
    -- The degree-`p` component `w'` of `w` still maps to `z`, and then so does `e • w'`.
    let w' : M := DirectSum.decompose M.grading.piece w p
    have hw' : f.hom w' = z := by
      rw [f.isHomogeneous.map_decompose, add_zero, hw,
        DirectSum.decompose_of_mem_same _ (smul_grading_piece_le he₀ N p hz)]
    refine ⟨⟨e • w', Submodule.smul_mem_pointwise_smul _ _ _
      (DirectSum.decompose M.grading.piece w p).property⟩, ?_⟩
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    ext
    rw [coe_smulPieceMap_apply, map_smul, hw', smul_smul, he.eq]
  · rintro ⟨x, hx⟩
    rw [← hx]
    ext
    simp only [coe_smulPieceMap_apply, ZeroMemClass.coe_zero]
    exact (hfg _).2 ⟨_, rfl⟩

/-- For homogeneous `e`, `e • M` is a homogeneous submodule of a graded module `M`. -/
theorem isHomogeneous_smul_top {s : ℤ} (he : e ∈ 𝒜 s) (M : GradedModuleCat.{v} 𝒜) :
    DirectSum.SetLike.IsHomogeneous M.grading.piece (e • (⊤ : Submodule k M)) := by
  rw [Submodule.pointwise_smul_def, Submodule.map_top]
  exact (LinearMap.isHomogeneous_distribSMul_toLinearMap M.grading.piece he).isHomogeneous_range

/-- For `e` of degree `s`, `e • Mₚ` consists of the elements of `e • M` of degree `p + s`. -/
theorem smul_grading_piece_eq_inf {s : ℤ} (he : e ∈ 𝒜 s) (M : GradedModuleCat.{v} 𝒜) (p : ℤ) :
    e • M.grading.piece p = M.grading.piece (p + s) ⊓ e • (⊤ : Submodule k M) := by
  rw [Submodule.pointwise_smul_def, Submodule.pointwise_smul_def, Submodule.map_top]
  exact LinearMap.IsHomogeneous.map_piece_eq_inf_range
    (LinearMap.isHomogeneous_distribSMul_toLinearMap M.grading.piece he) p

/-- The grading of `e • M` inherited from `M`, for homogeneous `e`: its degree-`p` piece consists
of the elements of `e • M` of degree `p` in `M`. -/
abbrev smulGrading {s : ℤ} (he : e ∈ 𝒜 s) (M : GradedModuleCat.{v} 𝒜) :
    InternalGrading k ↥(e • (⊤ : Submodule k M)) ℤ :=
  M.grading.submodule _ (isHomogeneous_smul_top he M)

/-- The degree-`p` elements of `e • M` are those of degree `p` in `M`. -/
theorem mem_smulGrading_piece_iff {s : ℤ} (he : e ∈ 𝒜 s) (M : GradedModuleCat.{v} 𝒜) {p : ℤ}
    {x : ↥(e • (⊤ : Submodule k M))} :
    x ∈ (smulGrading he M).piece p ↔ (x : M) ∈ M.grading.piece p :=
  M.grading.mem_submodule_piece _ _

/-- For `e` of degree `s`, the degree-`(p + s)` piece of `e • M` is `e • Mₚ`. -/
theorem map_subtype_smulGrading_piece {s : ℤ} (he : e ∈ 𝒜 s) (M : GradedModuleCat.{v} 𝒜) (p : ℤ) :
    ((smulGrading he M).piece (p + s)).map (e • (⊤ : Submodule k M)).subtype =
      e • M.grading.piece p := by
  rw [InternalGrading.submodule_piece, LinearMap.restrictScalars_self, Submodule.map_comap_subtype,
    smul_grading_piece_eq_inf he, inf_comm]

end SMulPiece

/-! ### The graded dimension of `e • M` -/

section SMulGradedDimension

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} (e : A) (M : GradedModuleCat.{v} 𝒜)

/-- A graded module that is finite-dimensional over `k` has finitely many nonzero subspaces
`e • Mₚ`, all finite-dimensional. -/
theorem hasFiniteLaurentSupport_smul_grading_piece [Module.Finite k M] :
    HasFiniteLaurentSupport k fun p => ↥(e • M.grading.piece p) := by
  refine ⟨fun p => inferInstance, M.grading.finite_piece_ne_bot.subset fun p hp hbot => hp ?_⟩
  simp [hbot]

/-- The **graded dimension of `e • M`**, `∑ₚ dim_k(e • Mₚ) qᵖ`, for a graded module that is
finite-dimensional over `k`. -/
def smulGradedDimension [Module.Finite k M] : LaurentPolynomial ℤ :=
  gradedDimension k (fun p => ↥(e • M.grading.piece p))
    (M.hasFiniteLaurentSupport_smul_grading_piece e)

@[simp]
theorem coeff_smulGradedDimension [Module.Finite k M] (p : ℤ) :
    (M.smulGradedDimension e).coeff p = Module.finrank k ↥(e • M.grading.piece p) :=
  coeff_gradedDimension _ p

variable {e} in
/-- For `e` of degree `s`, multiplication by `e` raises degrees by `s`, so `gdim_e(M)`, which counts
`e • Mₚ` in degree `p`, is `q^(-s)` times the graded dimension of `e • M` with its inherited
grading. -/
theorem smulGradedDimension_eq_T_mul_gradedDimension {s : ℤ} (he : e ∈ 𝒜 s) [Module.Finite k M] :
    M.smulGradedDimension e = T (-s) * gradedDimension k (fun p ↦ (smulGrading he M).piece p)
      (smulGrading he M).hasFiniteLaurentSupport := by
  rw [← gradedDimension_reindex_add]
  ext p
  rw [coeff_smulGradedDimension, coeff_gradedDimension, ← map_subtype_smulGrading_piece he M p,
    Submodule.finrank_map_subtype_eq]

/-- Acting by `0` has vanishing graded dimension. -/
@[simp]
theorem smulGradedDimension_zero [Module.Finite k M] :
    M.smulGradedDimension (0 : A) = 0 := by
  ext p
  have hbot : (0 : A) • M.grading.piece p = ⊥ := eq_bot_iff.mpr fun _ hx ↦ by
    rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx with ⟨_, _, rfl⟩
    simp
  simp [coeff_smulGradedDimension, hbot]

/-- A nonzero element acts nontrivially on a homogeneous piece of the regular module, so its
graded dimension there is nonzero. -/
theorem smulGradedDimension_regular_ne_zero [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    [Module.Finite k A] {f : A} (hf : f ≠ 0) :
    (regular (𝒜 := 𝒜)).smulGradedDimension f ≠ 0 := by
  intro h
  have hmul (x : A) : f * x = 0 := by
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => exact mul_zero _
    | add x y hx hy => rw [mul_add, hx, hy, zero_add]
    | @homogeneous p x =>
      have hz : f • 𝒜 p = ⊥ := by
        simpa [regular_grading_piece, Module.finrank_zero_iff, Submodule.subsingleton_iff_eq_bot]
          using congrArg (fun q : LaurentPolynomial ℤ ↦ q.coeff p) h
      have hx : f * (x : A) ∈ f • 𝒜 p :=
        (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨x, x.property, rfl⟩
      simpa only [hz, Submodule.mem_bot] using hx
  exact hf (by simpa only [mul_one] using hmul 1)

/-- If a graded module is concentrated in degree zero, the graded dimension of `e • M` is
constant. No idempotence assumption on `e` is needed. -/
theorem smulGradedDimension_eq_C_of_concentrated [Module.Finite k M]
    (hM : ∀ p, p ≠ 0 → M.grading.piece p = ⊥) :
    M.smulGradedDimension e =
      C (Module.finrank k ↥(e • M.grading.piece 0) : ℤ) := by
  ext p
  by_cases hp : p = 0
  · subst p
    simp
  · simp [coeff_smulGradedDimension, hM p hp, hp]

/-- Laurent inversion fixes the graded dimension of `e • M` for a degree-zero module. -/
theorem invert_smulGradedDimension_of_concentrated [Module.Finite k M]
    (hM : ∀ p, p ≠ 0 → M.grading.piece p = ⊥) :
    invert (M.smulGradedDimension e) = M.smulGradedDimension e := by
  rw [smulGradedDimension_eq_C_of_concentrated e M hM, invert_C]

/-- A nonzero idempotent graded dimension of a degree-zero module has positive
degree-zero dimension. No idempotence assumption on `e` is needed. -/
theorem finrank_smul_piece_zero_pos_of_concentrated [Module.Finite k M]
    (hM : ∀ p, p ≠ 0 → M.grading.piece p = ⊥) (h : M.smulGradedDimension e ≠ 0) :
    0 < Module.finrank k ↥(e • M.grading.piece 0) := by
  rw [smulGradedDimension_eq_C_of_concentrated e M hM] at h
  by_contra hn
  have hz : Module.finrank k ↥(e • M.grading.piece 0) = 0 := by omega
  exact h (by simp [hz])

variable {M}

/-- Isomorphic graded modules have the same graded dimension of `e • M`. -/
theorem smulGradedDimension_congr {N : GradedModuleCat.{v} 𝒜} [Module.Finite k M]
    [Module.Finite k N] (i : M ≅ N) : M.smulGradedDimension e = N.smulGradedDimension e :=
  gradedDimension_congr _ _ fun p => LinearEquiv.finrank_eq <|
    LinearEquiv.ofLinearMap (smulPieceMap e i.hom p) (smulPieceMap e i.inv p)
      (by rw [← smulPieceMap_comp, i.inv_hom_id, smulPieceMap_id])
      (by rw [← smulPieceMap_comp, i.hom_inv_id, smulPieceMap_id])

variable (M)

/-- Shifting the grading multiplies the graded dimension of `e • M` by a power of `q`:
`gdim_e(M{n}) = qⁿ gdim_e(M)`. -/
@[simp]
theorem smulGradedDimension_shiftObj [Module.Finite k M] (n : ℤ) :
    (M.shiftObj n).smulGradedDimension e = T n * M.smulGradedDimension e := by
  have h := gradedDimension_reindex_add (M.hasFiniteLaurentSupport_smul_grading_piece e) (-n)
  rw [neg_neg] at h
  rw [smulGradedDimension, smulGradedDimension, ← h]
  exact gradedDimension_congr _ _ fun p => by rw [InternalGrading.shift_piece]

/-- **A nonzero finite-dimensional graded module has nonzero graded dimension**, the case `e = 1`:
some homogeneous piece of `M` is nonzero. -/
theorem smulGradedDimension_one_ne_zero [Module.Finite k M] [Nontrivial M] :
    M.smulGradedDimension (1 : A) ≠ 0 := by
  rw [smulGradedDimension, Ne, gradedDimension_eq_zero_iff]
  intro h
  have hpiece : ∀ p, M.grading.piece p = ⊥ := fun p ↦ eq_bot_iff.2 fun x hx ↦ by
    have := (h p).elim ⟨(1 : A) • x, Submodule.smul_mem_pointwise_smul x (1 : A) _ hx⟩ 0
    simpa using congrArg Subtype.val this
  have hbot : (⊥ : Submodule k M) = ⊤ := by
    rw [← M.grading.isInternal.submodule_iSup_eq_top, funext hpiece, iSup_bot]
  exact not_subsingleton M ((Submodule.subsingleton_iff k).1 (subsingleton_iff_bot_eq_top.1 hbot))

variable {e} in
/-- **At `q = 1` the graded dimension of `e • M` is the dimension of `e • M`**, for `e` of degree
zero: the subspaces `e • Mₚ` form an internal direct sum decomposition of `e • M`. No idempotence
is needed. -/
@[simp]
theorem laurentEval_one_smulGradedDimension (he₀ : e ∈ 𝒜 0) [Module.Finite k M] :
    laurentEval (1 : ℤˣ) (M.smulGradedDimension e) =
      Module.finrank k ↥(e • (⊤ : Submodule k M)) := by
  have hind : iSupIndep fun p => e • M.grading.piece p :=
    M.grading.isInternal.submodule_iSupIndep.mono fun p => smul_grading_piece_le he₀ M p
  have hsup : ⨆ p, e • M.grading.piece p = e • (⊤ : Submodule k M) := by
    rw [← Submodule.smul_iSup', M.grading.isInternal.submodule_iSup_eq_top]
  rw [smulGradedDimension, laurentEval_one_gradedDimension, ← hsup,
    ← DirectSum.range_coeLinearMap,
    LinearMap.finrank_range_of_inj (f := DirectSum.coeLinearMap _) hind.dfinsupp_lsum_injective]

variable {M e}

/-- **The graded dimension of `e • M` is additive on short exact sequences** of graded modules
when `e` is an idempotent of degree zero. -/
theorem smulGradedDimension_shortExact (he : IsIdempotentElem e) (he₀ : e ∈ 𝒜 0)
    {S : ShortComplex (GradedModuleCat.{v} 𝒜)} (hS : S.ShortExact) [Module.Finite k S.X₁]
    [Module.Finite k S.X₂] [Module.Finite k S.X₃] :
    S.X₂.smulGradedDimension e = S.X₁.smulGradedDimension e + S.X₃.smulGradedDimension e := by
  exact gradedDimension_shortExact _ _ _ _
    (fun p => smulPieceMap_injective ((mono_iff_injective S.f).1 hS.mono_f) p)
    (fun p => exact_smulPieceMap he he₀ (exact_iff.1 hS.exact) p)
    (fun p => smulPieceMap_surjective ((epi_iff_surjective S.g).1 hS.epi_g) p)

end SMulGradedDimension

end TauCeti.GradedModuleCat
