/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InvariantForm.Basic
public import TauCeti.Algebra.Lie.KacMoody.RootSpace
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.InvariantForm.Basic
import TauCeti.Algebra.Lie.Coadjoint
import TauCeti.Algebra.Lie.KacMoody.CartanInjective
import TauCeti.Algebra.Lie.KacMoody.HighestWeight
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.End.DiagonalAction
import TauCeti.LinearAlgebra.LinearIndependent.Extend
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

/-!
# The invariant form of a symmetrizable Kac–Moody algebra

Let `A` be a symmetrizable generalized Cartan matrix with symmetrizer `d`, let `R` be a realization
of `A` in a vector space `H` over a field of characteristic zero, and let `𝔤` be the Kac–Moody
algebra `TauCeti.KacMoody.PresentedLieAlgebra R`. A standard invariant form on `H`
(`TauCeti.CartanRealization.InvariantForm`) is a symmetric bilinear form with
`(hᵢ, h) = αᵢ(h) / d i`. This file extends each of them to `𝔤`.

The extension is the unique bilinear form on `𝔤` that restricts to the given form on `H` and is
invariant, `(⁅x, y⁆, z) = -(y, ⁅x, z⁆)`. It is symmetric, satisfies `(eᵢ, fⱼ) = δᵢⱼ / d i`, makes
`𝔤_α` and `𝔤_β` orthogonal unless `α + β = 0`, and determines the bracket of opposite root vectors:
`⁅x, y⁆ = (x, y) ν⁻¹(α)` for `x ∈ 𝔤_α` and `y ∈ 𝔤_{-α}`. The realization need not be minimal, the
index set may be infinite, and `H` may be infinite-dimensional. The formula with `ν⁻¹` assumes
that `H` is finite-dimensional and its form is nondegenerate. In general the bracket formula uses
an element of the coroot span representing `α`.

The radical of the form is an ideal. When the form on `H` is nondegenerate, the radical is the
largest ideal meeting `H` trivially, so that the form on `𝔤` is nondegenerate exactly when there is
no such nonzero ideal. The absence of such ideals in the algebra presented by the Serre relations is
the Gabber–Kac theorem [Kac, Theorem 9.11], proved in `TauCeti.Algebra.Lie.KacMoody.GabberKac`.

Kac constructs the form by extending it step by step along the principal grading. Here it is
defined at once: any invariant form satisfies `α(h) (x, y) = (h, ⁅x, y⁆)` for `x ∈ 𝔤_α`, which
gives a formula for it. For `y ∈ 𝔤_{-α}`, induction on the height of `α` shows that `⁅x, y⁆` is a
multiple of the Cartan element corresponding to the coroot-span representative of `α`. Invariance
in smaller heights comes from the Jacobi identity. If `x`, `y`, `z` have weights `α`, `β`, `γ` with
sum zero, it reads `(x, ⁅y, z⁆) α + (y, ⁅z, x⁆) β + (z, ⁅x, y⁆) γ = 0`, so the three coefficients
agree unless the weights are proportional.

## Main definitions

* `TauCeti.KacMoody.invariantForm`: the invariant form on `𝔤` extending a standard invariant form
  on `H`.

## Main results

* `TauCeti.KacMoody.existsUnique_lieInvariant`, `TauCeti.KacMoody.eq_invariantForm_iff`: existence
  and uniqueness of the extension.
* `TauCeti.KacMoody.lieInvariant_invariantForm`, `TauCeti.KacMoody.isSymm_invariantForm`,
  `TauCeti.KacMoody.invariantForm_positiveGenerator_negativeGenerator_self`,
  `TauCeti.KacMoody.invariantForm_chevalleyInvolution`: its basic properties.
* `TauCeti.KacMoody.lie_eq_invariantForm_smul`,
  `TauCeti.KacMoody.lie_eq_invariantForm_smul_toDual_symm`: the bracket of opposite root vectors.
* `LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_kacMoodyRootSpace`,
  `LinearMap.BilinForm.lieInvariant.ext_kacMoody`: orthogonality of root spaces and determination of
  arbitrary invariant forms by their restriction to `H`.
* `LinearMap.BilinForm.lieInvariant.le_ker_of_disjoint_kacMoodyCartanSubalgebra`,
  `LinearMap.BilinForm.lieInvariant.nondegenerate_iff_kacMoody`,
  `LinearMap.BilinForm.lieInvariant.mem_ker_of_mem_kacMoodyRootSpace`,
  `TauCeti.KacMoody.ker_invariantForm_eq_iSup`: the radical.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Cambridge University Press, 1990,
  §§2.1–2.2 and Theorem 2.2.
-/

open LieAlgebra Module

namespace TauCeti.KacMoody

/-! ## Construction -/

section Construction

variable {I K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  {A : SymmetrizableDatum I} {R : CartanRealization (A.cartan.map (Int.cast : ℤ → K)) H}

variable (R) in
omit [CharZero K] in
private theorem cartanElement_injective' : Function.Injective (cartanElement R) :=
  cartanElement_injective A.isGeneralizedCartan.diag A.isGeneralizedCartan.offDiag_nonpos
    fun i j => (A.isGeneralizedCartan.zero_comm i j).1

/-- Auxiliary linear maps from which the invariant form is assembled. -/
private structure FormData (B : R.InvariantForm A) where
  /-- The element of the coroot span representing a combination of simple roots. -/
  corep : Dual K H →ₗ[K] H
  corep_root : ∀ i, corep (R.root i) = (A.symmetrizer i : K) • R.coroot i
  /-- The linear extension of the height. -/
  ht : Dual K H →ₗ[K] K
  ht_root : ∀ i, ht (R.root i) = 1
  /-- The height, read on the coroot span. -/
  coheight : H →ₗ[K] K
  coheight_coroot : ∀ i, coheight (R.coroot i) = (A.symmetrizer i : K)⁻¹
  /-- The projection onto the Cartan subalgebra. -/
  proj : PresentedLieAlgebra R →ₗ[K] H
  proj_cartanElement : ∀ h, proj (cartanElement R h) = h
  proj_of_ne : ∀ {α : Dual K H} {x}, α ≠ 0 → x ∈ rootSpace R α → proj x = 0
  /-- Division of a root vector by its height. -/
  divHeight : PresentedLieAlgebra R →ₗ[K] PresentedLieAlgebra R
  divHeight_apply : ∀ {α : Dual K H} {x}, x ∈ rootSpace R α → divHeight x = (ht α)⁻¹ • x

private theorem nonempty_formData (B : R.InvariantForm A) : Nonempty (FormData B) := by
  classical
  obtain ⟨t, ht⟩ := R.root_linearIndependent.exists_linearMap_forall_apply_eq
    fun i => (A.symmetrizer i : K) • R.coroot i
  obtain ⟨ht', hht⟩ := R.root_linearIndependent.exists_linearMap_forall_apply_eq fun _ => (1 : K)
  obtain ⟨l, hl⟩ := R.coroot_linearIndependent.exists_linearMap_forall_apply_eq
    fun i => (A.symmetrizer i : K)⁻¹
  obtain ⟨s, hs⟩ := (cartanElement R).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (cartanElement_injective' R))
  let P := (rootSpace R 0).subtype ∘ₗ
    internalProjection (iSupIndep_rootSpace R) (iSup_rootSpace_eq_top R) 0
  exact ⟨{
    corep := t, corep_root := ht
    ht := ht', ht_root := hht
    coheight := l, coheight_coroot := hl
    proj := s ∘ₗ P
    proj_cartanElement := fun h => by
      simpa [P, internalProjection_apply_of_mem _ _ (cartanElement_mem_rootSpace_zero R h)]
        using LinearMap.congr_fun hs h
    proj_of_ne := fun h hx => by
      simp [P, internalProjection_apply_eq_zero_of_mem_of_ne _ _ h hx]
    divHeight := (isInternal_rootSpace R).diagonalAlgHom (fun α => (ht' α)⁻¹)
    divHeight_apply := fun hx =>
      DirectSum.IsInternal.diagonalAlgHom_apply_of_mem (isInternal_rootSpace R) _ hx }⟩

namespace FormData

variable {B : R.InvariantForm A}
variable (D : FormData B)

/-- The bilinear form on the whole Kac–Moody algebra. -/
private noncomputable def form : LinearMap.BilinForm K (PresentedLieAlgebra R) :=
  B.form.compl₁₂ D.proj D.proj +
    LinearMap.comp (Module.Dual.kirillovForm (D.coheight ∘ₗ D.proj)) D.divHeight

private theorem form_apply (x y : PresentedLieAlgebra R) :
    D.form x y = B.form (D.proj x) (D.proj y) + D.coheight (D.proj ⁅D.divHeight x, y⁆) := by
  simp only [form, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    Module.Dual.kirillovForm_apply]

private theorem form_eq_zero {α β : Dual K H} {x y} (h : α + β ≠ 0) (hx : x ∈ rootSpace R α)
    (hy : y ∈ rootSpace R β) : D.form x y = 0 := by
  have h1 : D.proj ⁅x, y⁆ = 0 := D.proj_of_ne h (lie_mem_rootSpace R hx hy)
  have h2 : B.form (D.proj x) (D.proj y) = 0 := by
    by_cases hα : α = 0
    · rw [D.proj_of_ne (by simpa [hα] using h) hy, map_zero]
    · rw [D.proj_of_ne hα hx, map_zero, LinearMap.zero_apply]
  simp [form_apply, D.divHeight_apply hx, h1, h2]

private theorem form_cartanElement (h k : H) :
    D.form (cartanElement R h) (cartanElement R k) = B.form h k := by
  simp [form_apply, D.divHeight_apply (cartanElement_mem_rootSpace_zero R h), D.proj_cartanElement]

private theorem form_of_ne {α : Dual K H} {x} (hα : α ≠ 0) (hx : x ∈ rootSpace R α) (y) :
    D.form x y = (D.ht α)⁻¹ * D.coheight (D.proj ⁅x, y⁆) := by
  simp [form_apply, D.divHeight_apply hx, D.proj_of_ne hα hx]

private theorem form_symm (x y) : D.form x y = D.form y x := by
  refine induction_rootSpace₂ (R := R) (C := fun x y => D.form x y = D.form y x)
    (by simp) (by simp)
    (fun _ _ _ h h' => by simp [h, h'])
    (fun _ _ _ h h' => by simp [h, h']) ?_ x y
  intro α _ x hx β _ y hy
  by_cases h : α + β = 0
  · obtain rfl := eq_neg_of_add_eq_zero_right h
    by_cases hα : α = 0
    · subst hα
      rw [neg_zero] at hy
      obtain ⟨h, rfl⟩ := (mem_rootSpace_zero_iff R).1 hx
      obtain ⟨k, rfl⟩ := (mem_rootSpace_zero_iff R).1 hy
      rw [form_cartanElement, form_cartanElement, B.isSymm.eq]
    · rw [D.form_of_ne hα hx, D.form_of_ne (neg_ne_zero.2 hα) hy, ← lie_skew]
      simp only [map_neg, inv_neg, neg_mul, mul_neg]
  · rw [D.form_eq_zero h hx hy, D.form_eq_zero (by rwa [add_comm]) hy hx]

/-! ### Simple roots and the root lattice -/

private theorem form_corep {α : Dual K H} (hα : α ∈ R.rootLattice) (h : H) :
    B.form (D.corep α) h = α h := by
  rw [R.rootLattice_def] at hα
  have heq : Set.EqOn (B.form ∘ₗ D.corep) (LinearMap.id : Dual K H →ₗ[K] Dual K H)
      (Set.range R.root) := by
    rintro _ ⟨i, rfl⟩
    ext k
    simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq, D.corep_root, map_smul,
      LinearMap.smul_apply, smul_eq_mul, B.symmetrizer_mul_form_coroot]
  exact DFunLike.congr_fun (LinearMap.eqOn_span heq
    (Submodule.span_le_restrictScalars ℤ K (Set.range R.root) hα)) h

private theorem coheight_corep {α : Dual K H} (hα : α ∈ R.rootLattice) :
    D.coheight (D.corep α) = D.ht α := by
  rw [R.rootLattice_def] at hα
  have heq : Set.EqOn (D.coheight ∘ₗ D.corep) D.ht (Set.range R.root) := by
    rintro _ ⟨i, rfl⟩
    simp [D.corep_root, D.coheight_coroot, D.ht_root, A.symmetrizer_cast_ne_zero i]
  exact LinearMap.eqOn_span heq (Submodule.span_le_restrictScalars ℤ K (Set.range R.root) hα)

private theorem ht_eq_natCast {α : Dual K H} (hα : α ∈ R.posRootCone) :
    ∃ n : ℕ, D.ht α = n ∧ (n = 0 → α = 0) := by
  rw [R.posRootCone_def] at hα
  induction hα using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨1, by simp [D.ht_root], by simp⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, hn'⟩ := hx
    obtain ⟨m, hm, hm'⟩ := hy
    exact ⟨n + m, by simp [hn, hm], fun h => by simp [hn' (by omega), hm' (by omega)]⟩
  | smul c x _ hx =>
    obtain ⟨n, hn, hn'⟩ := hx
    refine ⟨c * n, by simp [map_nsmul, hn], fun h => ?_⟩
    rcases Nat.mul_eq_zero.1 h with rfl | h
    · simp
    · simp [hn' h]

/-- For `x ∈ 𝔤_α` and `y ∈ 𝔤_{-α}`, their bracket is `(x, y)` times the Cartan element
corresponding to the coroot-span representative `D.corep α`. -/
private def HasBracket (α : Dual K H) : Prop :=
  ∀ x ∈ rootSpace R α, ∀ y ∈ rootSpace R (-α), ⁅x, y⁆ = D.form x y • cartanElement R (D.corep α)

private theorem HasBracket.neg {α : Dual K H} (h : D.HasBracket α) : D.HasBracket (-α) := by
  intro x hx y hy
  rw [neg_neg] at hy
  rw [← lie_skew, h y hy x hx, D.form_symm, map_neg, map_neg, smul_neg]

private theorem hasBracket_zero : D.HasBracket 0 := fun x hx y hy => by
  rw [neg_zero] at hy
  obtain ⟨h, rfl⟩ := (mem_rootSpace_zero_iff R).1 hx
  obtain ⟨k, rfl⟩ := (mem_rootSpace_zero_iff R).1 hy
  simp

private theorem form_eq_of_lie_eq {α : Dual K H} (hα : α ∈ R.rootLattice) (h0 : D.ht α ≠ 0) {x y}
    (hx : x ∈ rootSpace R α) {c : K} (h : ⁅x, y⁆ = c • cartanElement R (D.corep α)) :
    D.form x y = c := by
  rw [D.form_of_ne (fun h => h0 (by rw [h, map_zero])) hx, h, map_smul, map_smul,
    D.proj_cartanElement, D.coheight_corep hα, smul_eq_mul]
  field_simp

private theorem lie_generators (i : I) :
    ⁅positiveGenerator R i, negativeGenerator R i⁆ =
      (A.symmetrizer i : K)⁻¹ • cartanElement R (D.corep (R.root i)) := by
  simp [D.corep_root, A.symmetrizer_cast_ne_zero i]

private theorem form_generators (i : I) :
    D.form (positiveGenerator R i) (negativeGenerator R i) = (A.symmetrizer i : K)⁻¹ :=
  D.form_eq_of_lie_eq (R.root_mem_rootLattice i) (by simp [D.ht_root])
    (positiveGenerator_mem_rootSpace R i) (D.lie_generators i)

/-! ### Cyclicity from the Jacobi identity -/

private theorem form_cartanElement_lie {β γ : Dual K H} (hβ : β ∈ R.rootLattice) (h0 : β + γ = 0)
    (sβ : D.HasBracket β) (h : H) {y z} (hy : y ∈ rootSpace R β) (hz : z ∈ rootSpace R γ) :
    D.form (cartanElement R h) ⁅y, z⁆ = β h * D.form y z := by
  obtain rfl := eq_neg_of_add_eq_zero_right h0
  rw [sβ y hy z hz, map_smul, form_cartanElement, B.isSymm.eq, D.form_corep hβ, smul_eq_mul,
    mul_comm]

private theorem cyclic_cartanElement {β γ : Dual K H} (hβ : β ∈ R.rootLattice) (h0 : β + γ = 0)
    (sβ : D.HasBracket β) (h : H) {y z} (hy : y ∈ rootSpace R β) (hz : z ∈ rootSpace R γ) :
    D.form (cartanElement R h) ⁅y, z⁆ = D.form y ⁅z, cartanElement R h⁆ ∧
      D.form (cartanElement R h) ⁅y, z⁆ = D.form z ⁅cartanElement R h, y⁆ := by
  rw [D.form_cartanElement_lie hβ h0 sβ h hy hz, ← lie_skew z,
    lie_cartanElement_of_mem_rootSpace R hy, lie_cartanElement_of_mem_rootSpace R hz,
    D.form_symm z, eq_neg_of_add_eq_zero_right h0]
  simp

/-- The Jacobi identity makes the trilinear form `(x, ⁅y, z⁆)` cyclic on root vectors whose
weights are not proportional. -/
private theorem cyclic_of_linearIndependent {α β γ : Dual K H} (hα : α ∈ R.rootLattice)
    (hβ : β ∈ R.rootLattice) (h0 : α + β + γ = 0) (hi : LinearIndependent K ![α, β])
    (sα : D.HasBracket α) (sβ : D.HasBracket β) (sγ : D.HasBracket γ) {x y z}
    (hx : x ∈ rootSpace R α) (hy : y ∈ rootSpace R β) (hz : z ∈ rootSpace R γ) :
    D.form x ⁅y, z⁆ = D.form y ⁅z, x⁆ ∧ D.form x ⁅y, z⁆ = D.form z ⁅x, y⁆ := by
  have h1 := sα x hx _ (by
    simpa [eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans h0)] using
      lie_mem_rootSpace R hy hz)
  have h2 := sβ y hy _ (by
    have : -β = γ + α := by rw [neg_eq_iff_add_eq_zero, ← h0]; abel
    simpa [this] using lie_mem_rootSpace R hz hx)
  have h3 := sγ z hz _ (by
    have : -γ = α + β := by rw [neg_eq_iff_add_eq_zero, ← h0]; abel
    simpa [this] using lie_mem_rootSpace R hx hy)
  have hJ := lie_jacobi x y z
  have hγ : γ = -α - β := by rw [← sub_eq_zero, ← h0]; abel
  rw [h1, h2, h3] at hJ
  simp only [← map_smul, ← map_add] at hJ
  rw [map_eq_zero_iff _ (cartanElement_injective' R)] at hJ
  have hf : (D.form x ⁅y, z⁆ - D.form z ⁅x, y⁆) • α +
      (D.form y ⁅z, x⁆ - D.form z ⁅x, y⁆) • β = 0 := by
    ext h
    have := congrArg (fun k => B.form k h) hJ
    simp only [hγ, map_add, map_sub, map_neg, map_smul, map_zero, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      smul_eq_mul, D.form_corep hα, D.form_corep hβ] at this
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
    linear_combination this
  obtain ⟨h, h'⟩ := LinearIndependent.pair_iff.1 hi _ _ hf
  exact ⟨by linear_combination h - h', by linear_combination h⟩

/-- Cyclicity of `(x, ⁅y, z⁆)` when `x` has weight `±αᵢ`. -/
private theorem cyclic_of_root {i : I} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {β γ : Dual K H}
    (hβ : β ∈ R.rootLattice) (h0 : ε • R.root i + β + γ = 0) (sα : D.HasBracket (ε • R.root i))
    (sβ : D.HasBracket β) (sγ : D.HasBracket γ) {x y z} (hx : x ∈ rootSpace R (ε • R.root i))
    (hy : y ∈ rootSpace R β) (hz : z ∈ rootSpace R γ) :
    D.form x ⁅y, z⁆ = D.form y ⁅z, x⁆ ∧ D.form x ⁅y, z⁆ = D.form z ⁅x, y⁆ := by
  have hα : ε • R.root i ∈ R.rootLattice := zsmul_mem (R.root_mem_rootLattice i) ε
  by_cases hi : LinearIndependent K ![ε • R.root i, β]
  · exact D.cyclic_of_linearIndependent hα hβ h0 hi sα sβ sγ hx hy hz
  have hne : ε • R.root i ≠ 0 := by
    rcases hε with rfl | rfl <;> simpa using R.root_linearIndependent.ne_zero i
  rw [LinearIndependent.pair_iff' hne] at hi
  push Not at hi
  obtain ⟨a, rfl⟩ := hi
  -- Now `β` is an integral multiple of `αᵢ`, so one of the three weights is zero or not a root.
  rw [← Int.cast_smul_eq_zsmul K, smul_smul] at hβ
  obtain ⟨k, hk⟩ := R.exists_intCast_eq_of_smul_root_mem_rootLattice i hβ
  have hβ' : a • ε • R.root i = k • R.root i := by
    rw [← Int.cast_smul_eq_zsmul K, smul_smul, hk, Int.cast_smul_eq_zsmul]
  rw [hβ'] at h0 sβ hy
  have hγ : γ = (-(ε + k)) • R.root i := by
    rw [← sub_eq_zero, ← h0, neg_smul, add_smul]; abel
  subst hγ
  by_cases hk0 : k = 0
  · subst hk0
    rw [zero_smul] at hy
    obtain ⟨h, rfl⟩ := (mem_rootSpace_zero_iff R).1 hy
    have := D.cyclic_cartanElement (zsmul_mem (R.root_mem_rootLattice i) _)
      (by rw [← add_smul]; simp) sγ h hz hx
    exact ⟨this.2.symm, this.2.symm.trans this.1⟩
  by_cases hkε : ε + k = 0
  · rw [hkε, neg_zero, zero_smul] at hz
    obtain ⟨h, rfl⟩ := (mem_rootSpace_zero_iff R).1 hz
    have := D.cyclic_cartanElement hα (by rw [← add_smul, hkε, zero_smul]) sα h hx hy
    exact ⟨this.1.symm.trans this.2, this.1.symm⟩
  by_cases hk1 : k = 1 ∨ k = -1
  · rw [rootSpace_zsmul_root_eq_bot R i (by omega) (by omega) (by omega), Submodule.mem_bot] at hz
    simp [hz]
  · rw [rootSpace_zsmul_root_eq_bot R i (by omega) (by omega) (by omega), Submodule.mem_bot] at hy
    simp [hy]

/-! ### The induction on the height -/

private theorem hasBracket_of_height {n : ℕ}
    (IH : ∀ m < n, ∀ α ∈ R.posRootCone, D.ht α = m → D.HasBracket α) {α : Dual K H}
    (hα : D.ht α = (n : K) - 1 ∨ D.ht α = (n : K) - 2) (hn : 2 ≤ n) : D.HasBracket α := by
  obtain ⟨m, hm, hmα⟩ : ∃ m < n, D.ht α = (m : ℕ) := by
    rcases hα with h | h
    · exact ⟨n - 1, by omega, by rw [h, Nat.cast_sub (by omega), Nat.cast_one]⟩
    · exact ⟨n - 2, by omega, by rw [h, Nat.cast_sub hn, Nat.cast_ofNat]⟩
  by_cases hpos : α ∈ R.posRootCone
  · exact IH m hm α hpos hmα
  by_cases hneg : -α ∈ R.posRootCone
  · obtain ⟨k, hk, hk0⟩ := D.ht_eq_natCast hneg
    rw [map_neg, hmα, neg_eq_iff_add_eq_zero, ← Nat.cast_add, Nat.cast_eq_zero] at hk
    exact absurd (neg_eq_zero.1 (hk0 (by omega))) fun h => hpos (h ▸ zero_mem _)
  · intro x hx
    rw [rootSpace_eq_bot_of_notMem_posRootCone_of_neg_notMem R hpos hneg, Submodule.mem_bot] at hx
    simp [hx]

include D in
private theorem lie_eq_zero_of_ne {i j : I} (hij : i ≠ j) {β γ : Dual K H}
    (h : β + R.root i = γ + R.root j) {x y} (hx : x ∈ rootSpace R β)
    (hy : y ∈ rootSpace R (-γ)) : ⁅x, y⁆ = 0 := by
  have hroot {i j : I} (hij : i ≠ j) : R.root j - R.root i ∉ R.posRootCone := fun hm => by
    obtain ⟨n, hn, hn0⟩ := D.ht_eq_natCast hm
    rw [map_sub, D.ht_root, D.ht_root, sub_self, eq_comm, Nat.cast_eq_zero] at hn
    exact hij (R.root_linearIndependent.injective (sub_eq_zero.1 (hn0 hn)).symm)
  have hmem := lie_mem_rootSpace R hx hy
  rw [show β + -γ = R.root j - R.root i by
      rw [eq_sub_of_add_eq h]; abel,
    rootSpace_eq_bot_of_notMem_posRootCone_of_neg_notMem R (hroot hij)
      (by rw [neg_sub]; exact hroot hij.symm), Submodule.mem_bot] at hmem
  exact hmem

/-- The two bracket pairings cancel when the weights satisfy `β + αᵢ = γ + αⱼ` and the
opposite-weight bracket formula is known at `β`. -/
private theorem form_lie_add_form_lie_eq_zero {i j : I} {β γ : Dual K H} (hβ : β ∈ R.rootLattice)
    (sβ : D.HasBracket β) (h : β + R.root i = γ + R.root j) {x y} (hx : x ∈ rootSpace R β)
    (hy : y ∈ rootSpace R (-γ)) :
    D.form (positiveGenerator R i) ⁅negativeGenerator R j, ⁅x, y⁆⁆ +
      D.form x ⁅⁅positiveGenerator R i, negativeGenerator R j⁆, y⁆ = 0 := by
  by_cases hij : i = j
  · subst hij
    obtain rfl := add_right_cancel h
    have hd := B.symmetrizer_mul_form_coroot i (D.corep β)
    rw [B.isSymm.eq, D.form_corep hβ] at hd
    rw [sβ x hx y hy, lie_smul, ← lie_skew (negativeGenerator R i),
      lie_cartanElement_negativeGenerator, lie_positiveGenerator_negativeGenerator_self,
      lie_cartanElement_of_mem_rootSpace R hy]
    simp only [neg_neg, map_smul, D.form_generators, LinearMap.neg_apply, smul_eq_mul]
    rw [← hd]
    have := A.symmetrizer_cast_ne_zero (R := K) i
    field_simp
    ring
  · simp [D.lie_eq_zero_of_ne hij h hx hy, lie_positiveGenerator_negativeGenerator_of_ne R hij]

/-- Invariance under `eᵢ` of the pairing of `x` with the iterated bracket `⁅fⱼ, y⁆`, deduced from
the bracket formula in smaller heights. -/
private theorem form_lie_lie_add_eq_zero {i j : I} {β γ : Dual K H} (hβ : β ∈ R.rootLattice)
    (h : β + R.root i = γ + R.root j) (sr : ∀ k, D.HasBracket (R.root k)) (sβ : D.HasBracket β)
    (sγ : D.HasBracket γ) (sδ : D.HasBracket (β - R.root j)) {x y} (hx : x ∈ rootSpace R β)
    (hy : y ∈ rootSpace R (-γ)) :
    D.form (positiveGenerator R i) ⁅x, ⁅negativeGenerator R j, y⁆⁆ +
      D.form x ⁅positiveGenerator R i, ⁅negativeGenerator R j, y⁆⁆ = 0 := by
  have h3 := D.form_lie_add_form_lie_eq_zero hβ sβ h hx hy
  have he : positiveGenerator R i ∈ rootSpace R ((1 : ℤ) • R.root i) := by simp
  have hf : negativeGenerator R j ∈ rootSpace R ((-1 : ℤ) • R.root j) := by simp
  set e := positiveGenerator R i
  set f := negativeGenerator R j
  obtain rfl : γ = β + R.root i - R.root j := eq_sub_of_add_eq h.symm
  have hδ : β - R.root j ∈ R.rootLattice := sub_mem hβ (R.root_mem_rootLattice j)
  have hu : ⁅x, f⁆ ∈ rootSpace R (β - R.root j) := by
    simpa [sub_eq_add_neg] using lie_mem_rootSpace R hx hf
  have hv : ⁅e, y⁆ ∈ rootSpace R (-(β - R.root j)) := by
    rw [show -(β - R.root j) = (1 : ℤ) • R.root i + -(β + R.root i - R.root j) by module]
    exact lie_mem_rootSpace R he hy
  have h1 := (D.cyclic_of_root (Or.inl rfl) hδ (by module) (by simpa using sr i) sδ sγ.neg
    he hu hy).1
  have h2 := D.cyclic_of_root (Or.inr rfl) (neg_mem hδ) (by module)
    (by simpa using (sr j).neg) sδ.neg sβ hf hv hx
  have h1' : D.form ⁅x, f⁆ ⁅y, e⁆ = -D.form ⁅x, f⁆ ⁅e, y⁆ := by rw [← lie_skew e, map_neg, neg_neg]
  rw [leibniz_lie x f y, leibniz_lie e f y, map_add, map_add]
  linear_combination h1 + h1' + h2.1 - h2.2 + D.form_symm ⁅e, y⁆ ⁅x, f⁆ + h3

/-- The inductive step: the bracket formula for a pair of iterated brackets. -/
private theorem lie_lie_lie_eq {n : ℕ} (hn : 2 ≤ n)
    (IH : ∀ m < n, ∀ α ∈ R.posRootCone, D.ht α = m → D.HasBracket α) {i j : I} {β γ : Dual K H}
    (hβ : β ∈ R.rootLattice) (hβn : D.ht β = (n : K) - 1) (h : β + R.root i = γ + R.root j)
    {x y} (hx : x ∈ rootSpace R β) (hy : y ∈ rootSpace R (-γ)) :
    ∃ c : K, ⁅⁅positiveGenerator R i, x⁆, ⁅negativeGenerator R j, y⁆⁆ =
      c • cartanElement R (D.corep (β + R.root i)) := by
  have hγ : γ = β + R.root i - R.root j := eq_sub_of_add_eq h.symm
  have sβ : D.HasBracket β := D.hasBracket_of_height IH (Or.inl hβn) hn
  have hγn : D.ht γ = (n : K) - 1 := by
    rw [hγ, map_sub, map_add, hβn, D.ht_root, D.ht_root]; ring
  have sγ : D.HasBracket γ := D.hasBracket_of_height IH (Or.inl hγn) hn
  have sδ : D.HasBracket (β - R.root j) :=
    D.hasBracket_of_height IH (Or.inr (by rw [map_sub, hβn, D.ht_root]; ring)) hn
  have sr (k : I) : D.HasBracket (R.root k) :=
    IH 1 (by omega) _ (R.root_mem_posRootCone k) (by rw [D.ht_root, Nat.cast_one])
  have hfy := lie_mem_rootSpace R (negativeGenerator_mem_rootSpace R j) hy
  have hxy := lie_mem_rootSpace R hx hfy
  have hey := lie_mem_rootSpace R (positiveGenerator_mem_rootSpace R i) hfy
  rw [show β + (-R.root j + -γ) = -R.root i by rw [hγ]; module] at hxy
  rw [show R.root i + (-R.root j + -γ) = -β by rw [hγ]; module] at hey
  refine ⟨D.form (positiveGenerator R i) ⁅x, ⁅negativeGenerator R j, y⁆⁆, ?_⟩
  rw [lie_lie, sr i _ (positiveGenerator_mem_rootSpace R i) _ hxy, sβ x hx _ hey,
    eq_neg_of_add_eq_zero_right (D.form_lie_lie_add_eq_zero hβ h sr sβ sγ sδ hx hy),
    map_add, map_add]
  module

private theorem rightNormedBracket_cases {α : Dual K H} {n : ℕ} (hα : D.ht α = n) (i : I)
    (w : List I) (hw : ((i :: w).map R.root).sum = α) :
    (n = 1 ∧ w = [] ∧ α = R.root i) ∨ (2 ≤ n ∧ ∃ j w', w = j :: w' ∧
      D.ht ((i :: w').map R.root).sum = (n : K) - 1 ∧
        ((i :: w').map R.root).sum + R.root j = α) := by
  have hlen (l : List I) : D.ht (l.map R.root).sum = l.length := by
    induction l with
    | nil => simp
    | cons k l ih => simp [D.ht_root, ih, add_comm]
  have hn : (i :: w).length = n := by
    rw [← hw, hlen] at hα; exact_mod_cast hα
  subst hn
  match w, hw with
  | [], hw => exact Or.inl ⟨rfl, rfl, by simpa using hw.symm⟩
  | j :: w', hw =>
    refine Or.inr ⟨by simp, j, w', rfl, by rw [hlen]; simp, ?_⟩
    rw [← hw]; simp only [List.map_cons, List.sum_cons]; abel

private theorem hasBracket_of_mem_posRootCone (n : ℕ) :
    ∀ α ∈ R.posRootCone, D.ht α = n → D.HasBracket α := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro α hα hn
  by_cases h0 : α = 0
  · exact h0 ▸ D.hasBracket_zero
  have hneg : -α ∉ R.posRootCone := fun h => h0 (R.isPointed_posRootCone _ hα h)
  have hn0 : D.ht α ≠ 0 := by
    obtain ⟨m, hm, hm0⟩ := D.ht_eq_natCast hα
    rw [hm, Nat.cast_ne_zero]
    exact fun h => h0 (hm0 h)
  have hαL := R.posRootCone_le_rootLattice hα
  intro x hx y hy
  rw [rootSpace_eq_span_rightNormedBracket_positiveGenerator R hneg] at hx
  rw [rootSpace_eq_span_rightNormedBracket_negativeGenerator R hneg] at hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨⟨i, w⟩, hw, rfl⟩ := hx
    obtain ⟨⟨j, v⟩, hv, rfl⟩ := hy
    have hv := neg_injective hv
    have hx := rightNormedBracket_positiveGenerator_mem_rootSpace R i w
    suffices ∃ c : K, ⁅rightNormedBracket (positiveGenerator R) i w,
        rightNormedBracket (negativeGenerator R) j v⁆ = c • cartanElement R (D.corep α) by
      obtain ⟨c, hc⟩ := this
      dsimp only
      rw [D.form_eq_of_lie_eq hαL hn0 (hw ▸ hx) hc, hc]
    rcases D.rightNormedBracket_cases hn i w hw with ⟨h1, rfl, hi⟩ | ⟨h2, k, w', rfl, hw1, hw2⟩ <;>
    rcases D.rightNormedBracket_cases hn j v hv with ⟨h1', rfl, hj⟩ | ⟨h2', l, v', rfl, -, hv2⟩
    · obtain rfl := R.root_linearIndependent.injective (hi.symm.trans hj)
      exact ⟨_, by rw [rightNormedBracket_nil, rightNormedBracket_nil, D.lie_generators, ← hi]⟩
    · omega
    · omega
    · rw [rightNormedBracket_cons, rightNormedBracket_cons, ← hw2]
      exact D.lie_lie_lie_eq h2 IH (R.sum_map_root_mem_rootLattice _) hw1 (hw2.trans hv2.symm)
        (rightNormedBracket_positiveGenerator_mem_rootSpace R i w')
        (rightNormedBracket_negativeGenerator_mem_rootSpace R j v')
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ h1 h2 => rw [add_lie, h1, h2, map_add, LinearMap.add_apply, add_smul]
  | add_right x y z _ _ _ h1 h2 => rw [lie_add, h1, h2, map_add, add_smul]
  | smul_left r x y _ _ h => rw [smul_lie, h, map_smul, LinearMap.smul_apply, smul_assoc]
  | smul_right r x y _ _ h => rw [lie_smul, h, map_smul, smul_assoc]

private theorem hasBracket_all (α : Dual K H) : D.HasBracket α := by
  by_cases hpos : α ∈ R.posRootCone
  · obtain ⟨n, hn, -⟩ := D.ht_eq_natCast hpos
    exact D.hasBracket_of_mem_posRootCone n α hpos hn
  by_cases hneg : -α ∈ R.posRootCone
  · obtain ⟨n, hn, -⟩ := D.ht_eq_natCast hneg
    simpa using (D.hasBracket_of_mem_posRootCone n _ hneg hn).neg
  · intro x hx
    rw [rootSpace_eq_bot_of_notMem_posRootCone_of_neg_notMem R hpos hneg, Submodule.mem_bot] at hx
    simp [hx]

private theorem form_lie_of_root {i : I} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {x}
    (hx : x ∈ rootSpace R (ε • R.root i)) (y z) : D.form ⁅x, y⁆ z = -D.form y ⁅x, z⁆ := by
  refine induction_rootSpace₂ (R := R) (C := fun y z => D.form ⁅x, y⁆ z = -D.form y ⁅x, z⁆)
    (by simp) (by simp)
    (fun _ _ _ h h' => by simp [h, h', add_comm])
    (fun _ _ _ h h' => by simp [h, h', add_comm]) ?_ y z
  intro β hβ y hy γ _ z hz
  by_cases h0 : ε • R.root i + β + γ = 0
  · obtain ⟨h1, h2⟩ := D.cyclic_of_root hε hβ h0 (D.hasBracket_all _) (D.hasBracket_all _)
      (D.hasBracket_all _) hx hy hz
    rw [D.form_symm, ← h2, h1, ← lie_skew, map_neg]
  · rw [D.form_eq_zero h0 (lie_mem_rootSpace R hx hy) hz,
      D.form_eq_zero (by rwa [← add_assoc, add_comm β]) hy (lie_mem_rootSpace R hx hz), neg_zero]

private theorem form_lie_cartanElement (h : H) (y z) :
    D.form ⁅cartanElement R h, y⁆ z = -D.form y ⁅cartanElement R h, z⁆ := by
  set x := cartanElement R h
  refine induction_rootSpace₂ (R := R) (C := fun y z => D.form ⁅x, y⁆ z = -D.form y ⁅x, z⁆)
    (by simp) (by simp)
    (fun _ _ _ h h' => by simp [h, h', add_comm])
    (fun _ _ _ h h' => by simp [h, h', add_comm]) ?_ y z
  intro β _ y hy γ _ z hz
  rw [lie_cartanElement_of_mem_rootSpace R hy, lie_cartanElement_of_mem_rootSpace R hz]
  by_cases h0 : β + γ = 0
  · simp [eq_neg_of_add_eq_zero_right h0]
  · simp [D.form_eq_zero h0 hy hz]

private theorem lieInvariant_form : D.form.lieInvariant (PresentedLieAlgebra R) := by
  intro x
  have hx : x ∈ LieSubalgebra.lieSpan K (PresentedLieAlgebra R) (Set.range (cartanElement R) ∪
      Set.range (positiveGenerator R) ∪ Set.range (negativeGenerator R)) := by
    rw [lieSpan_generators_eq_top]; trivial
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    rcases hx with (⟨h, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact D.form_lie_cartanElement h
    · exact D.form_lie_of_root (Or.inl rfl) (i := i) (by simp)
    · exact D.form_lie_of_root (Or.inr rfl) (i := i) (by simp)
  | zero => simp
  | add x x' _ _ h h' => intro y z; simp [add_lie, h y z, h' y z, add_comm]
  | smul r x _ h => intro y z; simp [h y z]
  | lie x x' _ _ h h' =>
    intro y z
    simp only [lie_lie x x', map_sub, LinearMap.sub_apply, h, h']
    ring

private theorem corep_mem_corootSpan {α : Dual K H} (hα : α ∈ R.rootLattice) :
    D.corep α ∈ R.corootSpan := by
  rw [R.rootLattice_def] at hα
  have hmap : (Submodule.span K (Set.range R.root)).map D.corep ≤ R.corootSpan := by
    rw [Submodule.map_span_le]
    rintro _ ⟨i, rfl⟩
    rw [D.corep_root]
    exact Submodule.smul_mem _ _ (R.coroot_mem_corootSpan i)
  exact hmap (Submodule.mem_map_of_mem
    (Submodule.span_le_restrictScalars ℤ K (Set.range R.root) hα))

end FormData

end Construction

public section

/-! ## Invariant forms and root spaces -/

section RootSpace

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  {R : CartanRealization (A.map (Int.cast : ℤ → K)) H}
  {Φ Ψ : LinearMap.BilinForm K (PresentedLieAlgebra R)}

/-- For an invariant form, the pairing of `h ∈ H` with a bracket `⁅x, y⁆`, where `x` has weight
`α`, is `α h * Φ x y`. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.apply_kacMoodyCartanElement_lie
    (hΦ : Φ.lieInvariant (PresentedLieAlgebra R)) {α : Dual K H} {x : PresentedLieAlgebra R}
    (hx : x ∈ rootSpace R α) (h : H) (y : PresentedLieAlgebra R) :
    Φ (cartanElement R h) ⁅x, y⁆ = α h * Φ x y := by
  exact hΦ.apply_lie_of_lie_eq_smul (lie_cartanElement_of_mem_rootSpace R hx h) y

/-- For an invariant form, the root spaces of `α` and `β` are orthogonal unless `α + β = 0`. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.apply_eq_zero_of_mem_kacMoodyRootSpace
    (hΦ : Φ.lieInvariant (PresentedLieAlgebra R)) {α β : Dual K H} (h : α + β ≠ 0)
    {x y : PresentedLieAlgebra R} (hx : x ∈ rootSpace R α) (hy : y ∈ rootSpace R β) :
    Φ x y = 0 := by
  obtain ⟨k, hk⟩ := DFunLike.ne_iff.1 h
  exact (hΦ.isSkewAdjoint_toEnd (cartanElement R k)).apply_eq_zero_of_mem_genEigenspace
    (IsSMulRegular.of_ne_zero hk)
    (Module.End.mem_genEigenspace_one.2 (lie_cartanElement_of_mem_rootSpace R hx k))
    (Module.End.mem_genEigenspace_one.2 (lie_cartanElement_of_mem_rootSpace R hy k))

/-- A root vector orthogonal to the opposite root space lies in the left kernel of an
invariant form. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.mem_ker_of_mem_kacMoodyRootSpace
    (hΦ : Φ.lieInvariant (PresentedLieAlgebra R)) {α : Dual K H}
    {x : PresentedLieAlgebra R} (hx : x ∈ rootSpace R α)
    (h : ∀ y ∈ rootSpace R (-α), Φ x y = 0) : x ∈ LinearMap.ker Φ := by
  refine LinearMap.mem_ker.2 (LinearMap.ext fun y => ?_)
  refine induction_rootSpace R (C := fun y => Φ x y = 0) (map_zero _)
    (fun _ _ h h' => by rw [map_add, h, h', add_zero]) (fun β _ y hy => ?_) y
  by_cases hβ : α + β = 0
  · exact h y (eq_neg_of_add_eq_zero_right hβ ▸ hy)
  · exact hΦ.apply_eq_zero_of_mem_kacMoodyRootSpace hβ hx hy

/-- An invariant form on a Kac–Moody algebra is determined by its restriction to `H`. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.ext_kacMoody [CharZero K]
    (hΦ : Φ.lieInvariant (PresentedLieAlgebra R)) (hΨ : Ψ.lieInvariant (PresentedLieAlgebra R))
    (h : ∀ x y, Φ (cartanElement R x) (cartanElement R y) =
      Ψ (cartanElement R x) (cartanElement R y)) : Φ = Ψ := by
  ext x y
  refine induction_rootSpace₂ (R := R) (C := fun x y => Φ x y = Ψ x y)
    (by simp) (by simp)
    (fun _ _ _ h h' => by simp [h, h'])
    (fun _ _ _ h h' => by simp [h, h']) ?_ x y
  intro α _ x hx β _ y hy
  by_cases h0 : α + β = 0
  · have hxy := lie_mem_rootSpace R hx hy
    rw [h0] at hxy
    obtain ⟨k, hk⟩ := (mem_rootSpace_zero_iff R).1 hxy
    by_cases hα : α = 0
    · subst hα
      rw [zero_add] at h0
      subst h0
      obtain ⟨x, rfl⟩ := (mem_rootSpace_zero_iff R).1 hx
      obtain ⟨y, rfl⟩ := (mem_rootSpace_zero_iff R).1 hy
      exact h x y
    · obtain ⟨l, hl⟩ := DFunLike.ne_iff.1 hα
      refine mul_left_cancel₀ hl ?_
      rw [← hΦ.apply_kacMoodyCartanElement_lie hx, ← hΨ.apply_kacMoodyCartanElement_lie hx, ← hk, h]
  · rw [hΦ.apply_eq_zero_of_mem_kacMoodyRootSpace h0 hx hy,
      hΨ.apply_eq_zero_of_mem_kacMoodyRootSpace h0 hx hy]

/-- An ideal of a Kac–Moody algebra meeting `H` trivially lies in the radical of every invariant
form. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.le_ker_of_disjoint_kacMoodyCartanSubalgebra
    [CharZero K] (hΦ : Φ.lieInvariant (PresentedLieAlgebra R))
    {J : LieIdeal K (PresentedLieAlgebra R)}
    (hJ : Disjoint J.toSubmodule (cartanSubalgebra R).toSubmodule) :
    J.toSubmodule ≤ LinearMap.ker Φ := by
  have hgr := J.toSubmodule.inf_iSup_iInf_eigenspace
    (f := fun h => ad K (PresentedLieAlgebra R) (cartanElement R h))
    (fun h _ hm => J.lie_mem hm) (DFunLike.coe : Dual K H → H → K)
  simp_rw [← rootSpace_def] at hgr
  rw [iSup_rootSpace_eq_top, inf_top_eq] at hgr
  rw [hgr]
  refine iSup_le fun α x ⟨hxJ, hx⟩ => hΦ.mem_ker_of_mem_kacMoodyRootSpace hx fun y hy => ?_
  rw [← rootSpace_zero_eq] at hJ
  by_cases hα : α = 0
  · rw [Submodule.disjoint_def.1 hJ x hxJ (hα ▸ hx), map_zero, LinearMap.zero_apply]
  · obtain ⟨l, hl⟩ := DFunLike.ne_iff.1 hα
    have hxy : ⁅x, y⁆ = 0 := Submodule.disjoint_def.1 hJ _ (lie_mem_left K _ J x y hxJ)
      (add_neg_cancel α ▸ lie_mem_rootSpace R hx hy)
    have := hΦ.apply_kacMoodyCartanElement_lie hx l y
    rw [hxy, map_zero, eq_comm] at this
    exact (mul_eq_zero.1 this).resolve_left hl

/-- A reflexive invariant form whose radical meets the Cartan subalgebra trivially is nondegenerate
exactly when every ideal meeting the Cartan subalgebra trivially is zero. -/
theorem _root_.LinearMap.BilinForm.lieInvariant.nondegenerate_iff_kacMoody
    [CharZero K] (hinv : Φ.lieInvariant (PresentedLieAlgebra R)) (href : Φ.IsRefl)
    (hdisj : Disjoint (LinearMap.ker Φ) (cartanSubalgebra R).toSubmodule) :
    Φ.Nondegenerate ↔ ∀ J : LieIdeal K (PresentedLieAlgebra R),
      Disjoint J.toSubmodule (cartanSubalgebra R).toSubmodule → J = ⊥ := by
  refine href.nondegenerate_iff_separatingLeft.trans ?_
  rw [LinearMap.separatingLeft_iff_ker_eq_bot]
  refine ⟨fun h J hJ => ?_, fun h => ?_⟩
  · rw [← LieSubmodule.toSubmodule_eq_bot, ← le_bot_iff, ← h]
    exact hinv.le_ker_of_disjoint_kacMoodyCartanSubalgebra hJ
  · have hker : (LieAlgebra.InvariantForm.orthogonal _ hinv ⊤).toSubmodule =
        LinearMap.ker Φ := by
      rw [LieAlgebra.InvariantForm.orthogonal_toSubmodule, LieSubmodule.top_toSubmodule,
        LinearMap.BilinForm.orthogonal_top_eq_ker href]
    have hbot := h _ (hker ▸ hdisj)
    rw [← hker, hbot, LieSubmodule.bot_toSubmodule]

end RootSpace

/-! ## The invariant form of a symmetrizable Kac–Moody algebra -/

section InvariantForm

variable {I K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
  {A : SymmetrizableDatum I} {R : CartanRealization (A.cartan.map (Int.cast : ℤ → K)) H}
  (B : R.InvariantForm A)

/-- The **standard invariant form** on the Kac–Moody algebra of a symmetrizable generalized Cartan
matrix: the unique invariant bilinear form extending a given standard invariant form on the
realization `H`. -/
noncomputable def invariantForm : LinearMap.BilinForm K (PresentedLieAlgebra R) :=
  (nonempty_formData B).some.form

/-- The standard invariant form is invariant under the adjoint action. -/
theorem lieInvariant_invariantForm : (invariantForm B).lieInvariant (PresentedLieAlgebra R) :=
  FormData.lieInvariant_form _

/-- The standard invariant form is symmetric. -/
theorem isSymm_invariantForm : (invariantForm B).IsSymm :=
  ⟨FormData.form_symm _⟩

/-- The standard invariant form restricts to the given form on `H`. -/
@[simp]
theorem invariantForm_cartanElement_cartanElement (x y : H) :
    invariantForm B (cartanElement R x) (cartanElement R y) = B.form x y :=
  FormData.form_cartanElement _ x y

/-- The standard invariant form is the only invariant form with the given restriction to `H`. -/
theorem eq_invariantForm_iff {Φ : LinearMap.BilinForm K (PresentedLieAlgebra R)} :
    Φ = invariantForm B ↔ Φ.lieInvariant (PresentedLieAlgebra R) ∧
      ∀ x y, Φ (cartanElement R x) (cartanElement R y) = B.form x y :=
  ⟨fun h => h ▸ ⟨lieInvariant_invariantForm B, invariantForm_cartanElement_cartanElement B⟩,
    fun h => h.1.ext_kacMoody (lieInvariant_invariantForm B) (by simp [h.2])⟩

/-- **Existence and uniqueness of the invariant form** (Kac, Theorem 2.2): a standard invariant form
on `H` extends uniquely to an invariant bilinear form on the Kac–Moody algebra. -/
theorem existsUnique_lieInvariant : ∃! Φ : LinearMap.BilinForm K (PresentedLieAlgebra R),
    Φ.lieInvariant (PresentedLieAlgebra R) ∧
      ∀ x y, Φ (cartanElement R x) (cartanElement R y) = B.form x y :=
  ⟨invariantForm B, (eq_invariantForm_iff B).1 rfl, fun _ => (eq_invariantForm_iff B).2⟩

/-- The normalization `(eᵢ, fᵢ) = 1 / d i`. -/
@[simp]
theorem invariantForm_positiveGenerator_negativeGenerator_self (i : I) :
    invariantForm B (positiveGenerator R i) (negativeGenerator R i) =
      (A.symmetrizer i : K)⁻¹ :=
  FormData.form_generators _ i

/-- The generators `eᵢ` and `fⱼ` are orthogonal for `i ≠ j`. -/
@[simp]
theorem invariantForm_positiveGenerator_negativeGenerator_of_ne {i j : I} (hij : i ≠ j) :
    invariantForm B (positiveGenerator R i) (negativeGenerator R j) = 0 :=
  (lieInvariant_invariantForm B).apply_eq_zero_of_mem_kacMoodyRootSpace
    (by rw [← sub_eq_add_neg]; exact sub_ne_zero.2 (R.root_linearIndependent.injective.ne hij))
    (positiveGenerator_mem_rootSpace R i) (negativeGenerator_mem_rootSpace R j)

/-- The normalization `(fᵢ, eᵢ) = 1 / d i`. -/
@[simp]
theorem invariantForm_negativeGenerator_positiveGenerator_self (i : I) :
    invariantForm B (negativeGenerator R i) (positiveGenerator R i) = (A.symmetrizer i : K)⁻¹ :=
  (isSymm_invariantForm B).eq _ _ |>.trans
    (invariantForm_positiveGenerator_negativeGenerator_self B i)

/-- The generators `fᵢ` and `eⱼ` are orthogonal for `i ≠ j`. -/
@[simp]
theorem invariantForm_negativeGenerator_positiveGenerator_of_ne {i j : I} (hij : i ≠ j) :
    invariantForm B (negativeGenerator R i) (positiveGenerator R j) = 0 :=
  (isSymm_invariantForm B).eq _ _ |>.trans
    (invariantForm_positiveGenerator_negativeGenerator_of_ne B hij.symm)

/-- The Cartan subalgebra is orthogonal to each raising generator. -/
@[simp]
theorem invariantForm_cartanElement_positiveGenerator (h : H) (i : I) :
    invariantForm B (cartanElement R h) (positiveGenerator R i) = 0 :=
  (lieInvariant_invariantForm B).apply_eq_zero_of_mem_kacMoodyRootSpace
    (by simpa using R.root_linearIndependent.ne_zero i)
    (cartanElement_mem_rootSpace_zero R h) (positiveGenerator_mem_rootSpace R i)

/-- Each raising generator is orthogonal to the Cartan subalgebra. -/
@[simp]
theorem invariantForm_positiveGenerator_cartanElement (i : I) (h : H) :
    invariantForm B (positiveGenerator R i) (cartanElement R h) = 0 :=
  (isSymm_invariantForm B).eq _ _ |>.trans (invariantForm_cartanElement_positiveGenerator B h i)

/-- The Cartan subalgebra is orthogonal to each lowering generator. -/
@[simp]
theorem invariantForm_cartanElement_negativeGenerator (h : H) (i : I) :
    invariantForm B (cartanElement R h) (negativeGenerator R i) = 0 :=
  (lieInvariant_invariantForm B).apply_eq_zero_of_mem_kacMoodyRootSpace
    (by simpa using R.root_linearIndependent.ne_zero i)
    (cartanElement_mem_rootSpace_zero R h) (negativeGenerator_mem_rootSpace R i)

/-- Each lowering generator is orthogonal to the Cartan subalgebra. -/
@[simp]
theorem invariantForm_negativeGenerator_cartanElement (i : I) (h : H) :
    invariantForm B (negativeGenerator R i) (cartanElement R h) = 0 :=
  (isSymm_invariantForm B).eq _ _ |>.trans (invariantForm_cartanElement_negativeGenerator B h i)

/-- The form vanishes on pairs of raising generators. -/
@[simp]
theorem invariantForm_positiveGenerator_positiveGenerator (i j : I) :
    invariantForm B (positiveGenerator R i) (positiveGenerator R j) = 0 := by
  refine (lieInvariant_invariantForm B).apply_eq_zero_of_mem_kacMoodyRootSpace ?_
    (positiveGenerator_mem_rootSpace R i) (positiveGenerator_mem_rootSpace R j)
  intro h
  have hj : -R.root i ∈ R.posRootCone :=
    (eq_neg_of_add_eq_zero_right h) ▸ R.root_mem_posRootCone j
  exact R.root_linearIndependent.ne_zero i
    (R.isPointed_posRootCone _ (R.root_mem_posRootCone i) hj)

/-- **The bracket of opposite root vectors** (Kac, Theorem 2.2(e)): `⁅x, y⁆ = (x, y) t` for `x` of
weight `α` and `y` of weight `-α`, where `t` is the element of the coroot span representing `α`.
The form on `H` may be degenerate. For `α` in the span of the simple roots, such a `t` exists by
`TauCeti.CartanRealization.InvariantForm.exists_mem_corootSpan_form_eq`. -/
theorem lie_eq_invariantForm_smul {α : Dual K H} {t : H} (ht : t ∈ R.corootSpan)
    (htα : ∀ h, B.form t h = α h) {x y : PresentedLieAlgebra R} (hx : x ∈ rootSpace R α)
    (hy : y ∈ rootSpace R (-α)) :
    ⁅x, y⁆ = invariantForm B x y • cartanElement R t := by
  by_cases hα : α ∈ R.rootLattice
  · let D := (nonempty_formData B).some
    have hker : D.corep α - t ∈ LinearMap.ker B.form := by
      refine LinearMap.mem_ker.2 (LinearMap.ext fun h => ?_)
      rw [map_sub, LinearMap.sub_apply, D.form_corep hα, htα, sub_self, LinearMap.zero_apply]
    have heq := Submodule.disjoint_def.1 B.disjoint_ker_form_corootSpan _ hker
      (sub_mem (D.corep_mem_corootSpan hα) ht)
    rw [← sub_eq_zero.1 heq]
    exact D.hasBracket_all α x hx y hy
  · rw [rootSpace_eq_bot_of_notMem_rootLattice R hα, Submodule.mem_bot] at hx
    simp [hx]

/-- For finite-dimensional `H` with a nondegenerate form and associated isomorphism `ν : H ≃ H*`,
the bracket of `x ∈ 𝔤_α` and `y ∈ 𝔤_{-α}` is `(x, y) ν⁻¹(α)` (Kac, Theorem 2.2(e)). -/
theorem lie_eq_invariantForm_smul_toDual_symm [FiniteDimensional K H] (hB : B.form.Nondegenerate)
    {α : Dual K H} {x y : PresentedLieAlgebra R} (hx : x ∈ rootSpace R α)
    (hy : y ∈ rootSpace R (-α)) :
    ⁅x, y⁆ = invariantForm B x y • cartanElement R ((B.form.toDual hB).symm α) := by
  have hxy := lie_mem_rootSpace R hx hy
  rw [add_neg_cancel] at hxy
  obtain ⟨k, hk⟩ := (mem_rootSpace_zero_iff R).1 hxy
  rw [← hk, ← map_smul]
  congr 1
  refine (B.form.toDual hB).injective (LinearMap.ext fun h => ?_)
  have := (lieInvariant_invariantForm B).apply_kacMoodyCartanElement_lie hx h y
  rw [← hk, invariantForm_cartanElement_cartanElement, B.isSymm.eq] at this
  simp [LinearMap.BilinForm.toDual_def, this, mul_comm]

/-- The standard invariant form is preserved by the Chevalley involution. -/
@[simp]
theorem invariantForm_chevalleyInvolution (x y : PresentedLieAlgebra R) :
    invariantForm B (chevalleyInvolution R x) (chevalleyInvolution R y) = invariantForm B x y := by
  have h := (eq_invariantForm_iff B).2 ⟨(lieInvariant_invariantForm B).compl₁₂
    (chevalleyInvolution R : PresentedLieAlgebra R →ₗ⁅K⁆ PresentedLieAlgebra R), by simp⟩
  simpa using LinearMap.congr_fun₂ h x y

/-- The form vanishes on pairs of lowering generators. -/
@[simp]
theorem invariantForm_negativeGenerator_negativeGenerator (i j : I) :
    invariantForm B (negativeGenerator R i) (negativeGenerator R j) = 0 := by
  simpa only [chevalleyInvolution_positiveGenerator, map_neg, LinearMap.neg_apply, neg_neg] using
    (invariantForm_chevalleyInvolution B (positiveGenerator R i) (positiveGenerator R j)).trans
      (invariantForm_positiveGenerator_positiveGenerator B i j)

/-- The invariant form pairs `n⁺` trivially with the root spaces of nonnegative weight. -/
theorem invariantForm_eq_zero_of_mem_positiveSubalgebra {x y : PresentedLieAlgebra R}
    (hx : x ∈ positiveSubalgebra R) {β : Dual K H} (hβ : β ∈ R.posRootCone)
    (hy : y ∈ rootSpace R β) : invariantForm B x y = 0 := by
  have hx' : x ∈ (positiveSubalgebra R).toSubmodule := hx
  rw [positiveSubalgebra_toSubmodule_eq_biSup_rootSpace] at hx'
  have hle : (⨆ α ∈ {α : Dual K H | α ∈ R.posRootCone ∧ α ≠ 0}, rootSpace R α) ≤
      LinearMap.ker ((invariantForm B).flip y) := by
    refine iSup₂_le fun α hα z hz => ?_
    refine (lieInvariant_invariantForm B).apply_eq_zero_of_mem_kacMoodyRootSpace (fun h => ?_) hz hy
    exact hα.2 (R.isPointed_posRootCone _ hα.1 (eq_neg_of_add_eq_zero_right h ▸ hβ))
  exact hle hx'

/-! ### The radical -/

/-- The invariant form viewed as an equivariant map to the dual of the adjoint module. -/
noncomputable def invariantFormHom :
    PresentedLieAlgebra R →ₗ⁅K, PresentedLieAlgebra R⁆ Dual K (PresentedLieAlgebra R) :=
  LieModule.maxTrivLinearMapEquivLieModuleHom
    ⟨invariantForm B, ((invariantForm B).lieInvariant_iff (L := PresentedLieAlgebra R)).1
      (lieInvariant_invariantForm B)⟩

/-- The underlying linear map of the invariant-form morphism is the invariant form. -/
@[simp]
theorem toLinearMap_invariantFormHom : (invariantFormHom B).toLinearMap = invariantForm B := by
  rw [invariantFormHom, LieModule.toLinearMap_maxTrivLinearMapEquivLieModuleHom]

/-- The radical of the invariant form is the sum of its intersections with the root spaces. -/
theorem ker_invariantForm_eq_iSup :
    LinearMap.ker (invariantForm B) =
      ⨆ α, LinearMap.ker (invariantForm B) ⊓ rootSpace R α := by
  have h := (invariantFormHom B).ker.inf_iSup_kacMoodyWeightSpace
  simpa only [weightSpace_eq_rootSpace, iSup_rootSpace_eq_top, inf_top_eq,
    LieModuleHom.ker_toSubmodule, toLinearMap_invariantFormHom] using h

end InvariantForm

end

end TauCeti.KacMoody
