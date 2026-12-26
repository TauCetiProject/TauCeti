/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The inertia index of three Lagrangian subspaces

Let `(V, σ)` be a real symplectic vector space and `L₁, L₂, L₃` subspaces of `V`. The quadratic
form
`q(x₁, x₂, x₃) = σ(x₁, x₂) + σ(x₂, x₃) + σ(x₃, x₁)`
on `L₁ × L₂ × L₃` is the *inertia form* of the triple, and its signature `sigPos q - sigNeg q` is
the *inertia index* `τ(L₁, L₂, L₃)` of Kashiwara and Schapira, also called the Maslov index of a
triple of Lagrangians. In microlocal sheaf theory it fixes the degree shift of a microstalk: for a
sheaf whose microsupport is a smooth Lagrangian `Λ` near `p`, the microstalk at `p` computed with a
test function `φ` is shifted by `½(τ(λ₀, T_pΛ, T_pΛ_φ) + n - dim(λ₀ ∩ T_pΛ))`, where `λ₀` is the
tangent space of the cotangent fibre and `Λ_φ` the graph of `dφ`.

The cyclic order of the three terms of `q` is part of the definition: with `σ(x₁, x₃)` in place of
`σ(x₃, x₁)` the index is negated by
`TauCeti.SymplecticForm.signature_eq_neg_inertiaIndex_of_reverse_last`. The computed value
`TauCeti.SymplecticForm.inertiaIndex_span_singleton_add_eq_neg_one` pins the sign.

## Main definitions

* `TauCeti.SymplecticForm.inertiaForm σ L₁ L₂ L₃`: the quadratic form `q` above.
* `TauCeti.SymplecticForm.inertiaIndex σ L₁ L₂ L₃`: its signature, an integer.

## Main results

* `TauCeti.SymplecticForm.inertiaIndex_rotate`, `inertiaIndex_swap_left`,
  `inertiaIndex_swap_right`, `inertiaIndex_swap_outer`: `τ` is invariant under cyclic permutations
  and changes sign under transpositions of its entries.
* `TauCeti.SymplecticForm.inertiaIndex_self_left`, `inertiaIndex_self_right`,
  `inertiaIndex_self_outer`: `τ` vanishes when two entries agree.
* `TauCeti.SymplecticForm.inertiaIndex_map`: `τ` is invariant under linear symplectomorphisms.
* `TauCeti.SymplecticForm.inertiaIndex_prod`: `τ` is additive under direct sums.
* `TauCeti.SymplecticForm.inertiaIndex_rescale_of_pos`, `inertiaIndex_rescale_of_neg`: `τ` is
  unchanged when `σ` is multiplied by a positive scalar and changes sign when it is multiplied by
  a negative one; in particular it changes sign with `σ`.
* `TauCeti.SymplecticForm.mem_radical_inertiaForm_iff` and
  `TauCeti.SymplecticForm.finrank_radical_inertiaForm`: for Lagrangian entries the radical of `q`
  consists of the `(x₁, x₂, x₃)` with `x₃ - x₂ ∈ L₁`, `x₁ - x₃ ∈ L₂` and `x₂ - x₁ ∈ L₃`, and has
  dimension `dim(L₂ ∩ L₃) + dim(L₃ ∩ L₁) + dim(L₁ ∩ L₂)`.
* `TauCeti.SymplecticForm.inertiaIndex_modEq`: for Lagrangian subspaces of a symplectic space of
  dimension `2n`, `τ(L₁, L₂, L₃) ≡ n + dim(L₁ ∩ L₂) + dim(L₂ ∩ L₃) + dim(L₃ ∩ L₁) (mod 2)`.
* `TauCeti.SymplecticForm.inertiaIndex_span_singleton_add_eq_neg_one`: if `σ(e₀, e₁) = 1`, then
  `τ(ℝe₀, ℝe₁, ℝ(e₀ + e₁)) = -1`.

## References

* M. Kashiwara, P. Schapira, *Sheaves on manifolds*, Grundlehren Math. Wiss. 292, Springer (1990),
  §A.3.
* S. Guillermou, *Sheaves and symplectic geometry of cotangent bundles*, arXiv:1905.07341, §1.4,
  (1.4.3).
-/

public section

open Module QuadraticMap

namespace TauCeti

namespace SymplecticForm

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

section Def

variable (σ : SymplecticForm V) (L₁ L₂ L₃ : Submodule ℝ V)

/-- The **inertia form** of three subspaces `L₁, L₂, L₃` of a symplectic vector space: the
quadratic form `q(x₁, x₂, x₃) = σ(x₁, x₂) + σ(x₂, x₃) + σ(x₃, x₁)` on `L₁ × L₂ × L₃`, the diagonal
of the bilinear form `((x₁, x₂, x₃), (y₁, y₂, y₃)) ↦ σ(x₁, y₂) + σ(x₂, y₃) + σ(x₃, y₁)`. -/
noncomputable def inertiaForm : QuadraticForm ℝ (L₁ × L₂ × L₃) :=
  LinearMap.BilinMap.toQuadraticMap
    (σ.toBilinForm.compl₁₂ (L₁.subtype ∘ₗ LinearMap.fst ℝ L₁ (L₂ × L₃))
        (L₂.subtype ∘ₗ LinearMap.fst ℝ L₂ L₃ ∘ₗ LinearMap.snd ℝ L₁ (L₂ × L₃)) +
      σ.toBilinForm.compl₁₂
        (L₂.subtype ∘ₗ LinearMap.fst ℝ L₂ L₃ ∘ₗ LinearMap.snd ℝ L₁ (L₂ × L₃))
        (L₃.subtype ∘ₗ LinearMap.snd ℝ L₂ L₃ ∘ₗ LinearMap.snd ℝ L₁ (L₂ × L₃)) +
      σ.toBilinForm.compl₁₂
        (L₃.subtype ∘ₗ LinearMap.snd ℝ L₂ L₃ ∘ₗ LinearMap.snd ℝ L₁ (L₂ × L₃))
        (L₁.subtype ∘ₗ LinearMap.fst ℝ L₁ (L₂ × L₃)))

@[simp]
theorem inertiaForm_apply (x : L₁ × L₂ × L₃) :
    σ.inertiaForm L₁ L₂ L₃ x = σ x.1 x.2.1 + σ x.2.1 x.2.2 + σ x.2.2 x.1 :=
  (rfl)

/-- The **inertia index** `τ(L₁, L₂, L₃)` of three subspaces of a symplectic vector space: the
signature `sigPos q - sigNeg q` of their inertia form `q`. It is the Kashiwara–Schapira index of a
triple of Lagrangian subspaces. -/
noncomputable def inertiaIndex : ℤ :=
  (sigPos (σ.inertiaForm L₁ L₂ L₃) : ℤ) - sigNeg (σ.inertiaForm L₁ L₂ L₃)

theorem inertiaIndex_def :
    σ.inertiaIndex L₁ L₂ L₃ =
      (sigPos (σ.inertiaForm L₁ L₂ L₃) : ℤ) - sigNeg (σ.inertiaForm L₁ L₂ L₃) :=
  (rfl)

/-- The polar form of the inertia form:
`polar q x y = σ(x₃ - x₂, y₁) + σ(x₁ - x₃, y₂) + σ(x₂ - x₁, y₃)`. -/
theorem polar_inertiaForm (x y : L₁ × L₂ × L₃) :
    polar (σ.inertiaForm L₁ L₂ L₃) x y =
      σ ((x.2.2 : V) - x.2.1) y.1 + σ ((x.1 : V) - x.2.2) y.2.1 +
        σ ((x.2.1 : V) - x.1) y.2.2 := by
  obtain ⟨x₁, x₂, x₃⟩ := x
  obtain ⟨y₁, y₂, y₃⟩ := y
  simp only [polar, inertiaForm_apply, Prod.mk_add_mk, Submodule.coe_add, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]
  linear_combination -(σ.neg_eq x₂ y₁ + σ.neg_eq x₃ y₂ + σ.neg_eq x₁ y₃)

end Def

variable {σ : SymplecticForm V} {L₁ L₂ L₃ : Submodule ℝ V}

/-- Equivalent inertia forms have equal inertia indices. -/
private theorem inertiaIndex_eq_of_equivalent {σ' : SymplecticForm W}
    {L₁' L₂' L₃' : Submodule ℝ W}
    (h : (σ.inertiaForm L₁ L₂ L₃).Equivalent (σ'.inertiaForm L₁' L₂' L₃')) :
    σ.inertiaIndex L₁ L₂ L₃ = σ'.inertiaIndex L₁' L₂' L₃' := by
  rw [inertiaIndex_def, inertiaIndex_def, h.sigPos_eq, h.sigNeg_eq]

/-- If an inertia form is equivalent to the negative of another, their inertia indices are
opposite. -/
private theorem inertiaIndex_eq_neg_of_equivalent {σ' : SymplecticForm W}
    {L₁' L₂' L₃' : Submodule ℝ W}
    (h : (σ.inertiaForm L₁ L₂ L₃).Equivalent (-σ'.inertiaForm L₁' L₂' L₃')) :
    σ.inertiaIndex L₁ L₂ L₃ = -σ'.inertiaIndex L₁' L₂' L₃' := by
  rw [inertiaIndex_def, inertiaIndex_def, h.sigPos_eq, h.sigNeg_eq, sigPos_neg, sigNeg_neg]
  ring

/-! ### Symmetries -/

section Symmetry

variable (σ L₁ L₂ L₃)

/-- The inertia index is invariant under cyclic permutations of its entries. -/
theorem inertiaIndex_rotate : σ.inertiaIndex L₂ L₃ L₁ = σ.inertiaIndex L₁ L₂ L₃ := by
  -- The cyclic permutation `(x₁, x₂, x₃) ↦ (x₂, x₃, x₁)` carries one inertia form to the other.
  let e := (LinearEquiv.prodComm ℝ L₁ (L₂ × L₃)).trans (LinearEquiv.prodAssoc ℝ L₂ L₃ L₁)
  have he : ∀ x : L₁ × L₂ × L₃, e x = (x.2.1, x.2.2, x.1) := fun _ ↦ rfl
  have key : ∀ x, σ.inertiaForm L₂ L₃ L₁ (e x) = σ.inertiaForm L₁ L₂ L₃ x := fun x ↦ by
    rw [he, inertiaForm_apply, inertiaForm_apply]
    ring
  exact (inertiaIndex_eq_of_equivalent ⟨⟨e, key⟩⟩).symm

/-- Exchanging the first two entries changes the sign of the inertia index. -/
theorem inertiaIndex_swap_left : σ.inertiaIndex L₂ L₁ L₃ = -σ.inertiaIndex L₁ L₂ L₃ := by
  -- The transposition `(x₂, x₁, x₃) ↦ (x₁, x₂, x₃)` carries one inertia form to minus the other.
  let e := (LinearEquiv.prodAssoc ℝ L₂ L₁ L₃).symm.trans
    (((LinearEquiv.prodComm ℝ L₂ L₁).prodCongr (LinearEquiv.refl ℝ L₃)).trans
      (LinearEquiv.prodAssoc ℝ L₁ L₂ L₃))
  have he : ∀ x : L₂ × L₁ × L₃, e x = (x.2.1, x.1, x.2.2) := fun _ ↦ rfl
  have key : ∀ x, (-σ.inertiaForm L₁ L₂ L₃) (e x) = σ.inertiaForm L₂ L₁ L₃ x := fun x ↦ by
    rw [he, neg_apply, inertiaForm_apply, inertiaForm_apply]
    linear_combination σ.neg_eq x.2.1 x.1 + σ.neg_eq x.1 x.2.2 + σ.neg_eq x.2.2 x.2.1
  exact inertiaIndex_eq_neg_of_equivalent ⟨⟨e, key⟩⟩

/-- Exchanging the last two entries changes the sign of the inertia index. -/
theorem inertiaIndex_swap_right : σ.inertiaIndex L₁ L₃ L₂ = -σ.inertiaIndex L₁ L₂ L₃ := by
  rw [← inertiaIndex_rotate σ L₁ L₃ L₂, inertiaIndex_swap_left, inertiaIndex_rotate]

/-- Exchanging the first and the last entry changes the sign of the inertia index. -/
theorem inertiaIndex_swap_outer : σ.inertiaIndex L₃ L₂ L₁ = -σ.inertiaIndex L₁ L₂ L₃ := by
  rw [← inertiaIndex_rotate σ L₃ L₂ L₁, inertiaIndex_swap_left]

/-- The inertia index vanishes when the first and the last entry agree. -/
@[simp]
theorem inertiaIndex_self_outer (L L' : Submodule ℝ V) : σ.inertiaIndex L L' L = 0 := by
  have := inertiaIndex_swap_outer σ L L' L
  omega

/-- The inertia index vanishes when the first two entries agree. -/
@[simp]
theorem inertiaIndex_self_left (L L' : Submodule ℝ V) : σ.inertiaIndex L L L' = 0 := by
  rw [← inertiaIndex_rotate, inertiaIndex_self_outer]

/-- The inertia index vanishes when the last two entries agree. -/
@[simp]
theorem inertiaIndex_self_right (L L' : Submodule ℝ V) : σ.inertiaIndex L' L L = 0 := by
  rw [inertiaIndex_rotate, inertiaIndex_self_outer]

end Symmetry

/-! ### Naturality, direct sums and rescaling -/

section Naturality

variable (L₁ L₂ L₃)

/-- The inertia index is invariant under linear symplectomorphisms. -/
theorem inertiaIndex_map {σ' : SymplecticForm W} {e : V ≃ₗ[ℝ] W}
    (he : IsSymplectomorphism σ σ' e) :
    σ'.inertiaIndex (L₁.map (e : V →ₗ[ℝ] W)) (L₂.map (e : V →ₗ[ℝ] W))
        (L₃.map (e : V →ₗ[ℝ] W)) = σ.inertiaIndex L₁ L₂ L₃ := by
  refine (inertiaIndex_eq_of_equivalent ⟨⟨(e.submoduleMap L₁).prodCongr
    ((e.submoduleMap L₂).prodCongr (e.submoduleMap L₃)), fun x ↦ ?_⟩⟩).symm
  simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.prodCongr_apply, inertiaForm_apply,
    LinearEquiv.submoduleMap_apply, he.apply]

/-- The inertia form of the direct sum of two symplectic spaces, for product subspaces, is the
orthogonal product of the inertia forms of the factors. -/
private theorem inertiaForm_prod_equivalent (σ : SymplecticForm V) (σ' : SymplecticForm W)
    (L₁' L₂' L₃' : Submodule ℝ W) :
    ((σ.prod σ').inertiaForm (L₁.prod L₁') (L₂.prod L₂') (L₃.prod L₃')).Equivalent
      ((σ.inertiaForm L₁ L₂ L₃).prod (σ'.inertiaForm L₁' L₂' L₃')) :=
  ⟨⟨((Submodule.prodEquiv L₁ L₁').prodCongr ((Submodule.prodEquiv L₂ L₂').prodCongr
    (Submodule.prodEquiv L₃ L₃'))).trans (((LinearEquiv.refl ℝ (L₁ × L₁')).prodCongr
      (LinearEquiv.prodProdProdComm ℝ L₂ L₂' L₃ L₃')).trans
        (LinearEquiv.prodProdProdComm ℝ L₁ L₁' (L₂ × L₃) (L₂' × L₃'))), fun x ↦ by
    simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, LinearEquiv.prodProdProdComm_apply, QuadraticMap.prod_apply,
      inertiaForm_apply, prod_apply, Submodule.prodEquiv_apply]
    ring⟩⟩

/-- The inertia index is additive under direct sums of symplectic vector spaces. -/
theorem inertiaIndex_prod [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (σ : SymplecticForm V) (σ' : SymplecticForm W) (L₁' L₂' L₃' : Submodule ℝ W) :
    (σ.prod σ').inertiaIndex (L₁.prod L₁') (L₂.prod L₂') (L₃.prod L₃') =
      σ.inertiaIndex L₁ L₂ L₃ + σ'.inertiaIndex L₁' L₂' L₃' := by
  have h := inertiaForm_prod_equivalent L₁ L₂ L₃ σ σ' L₁' L₂' L₃'
  rw [inertiaIndex_def, inertiaIndex_def, inertiaIndex_def, h.sigPos_eq, h.sigNeg_eq,
    QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod]
  push_cast
  ring

variable (σ)

/-- Rescaling the symplectic form rescales the inertia form. -/
@[simp]
theorem inertiaForm_rescale (c : ℝ) (hc : c ≠ 0) :
    (σ.rescale c hc).inertiaForm L₁ L₂ L₃ = c • σ.inertiaForm L₁ L₂ L₃ := by
  ext x
  simp only [inertiaForm_apply, rescale_apply, smul_apply, smul_eq_mul]
  ring

/-- Multiplying the symplectic form by a positive scalar leaves the inertia index unchanged. -/
theorem inertiaIndex_rescale_of_pos {c : ℝ} (hc : 0 < c) :
    (σ.rescale c hc.ne').inertiaIndex L₁ L₂ L₃ = σ.inertiaIndex L₁ L₂ L₃ := by
  rw [inertiaIndex_def, inertiaIndex_def, inertiaForm_rescale,
    QuadraticForm.sigPos_smul_of_pos _ hc, QuadraticForm.sigNeg_smul_of_pos _ hc]

/-- Multiplying the symplectic form by a negative scalar changes the sign of the inertia index.
With `c = -1` this says that `τ` changes sign with `σ`. -/
theorem inertiaIndex_rescale_of_neg {c : ℝ} (hc : c < 0) :
    (σ.rescale c hc.ne).inertiaIndex L₁ L₂ L₃ = -σ.inertiaIndex L₁ L₂ L₃ := by
  rw [inertiaIndex_def, inertiaIndex_def, inertiaForm_rescale,
    QuadraticForm.sigPos_smul_of_neg _ hc, QuadraticForm.sigNeg_smul_of_neg _ hc]
  ring

end Naturality

/-! ### The radical and the parity of the inertia index -/

section Parity

/-- For Lagrangian `L₁, L₂, L₃`, a triple `(x₁, x₂, x₃)` lies in the radical of the inertia form
exactly when `x₃ - x₂ ∈ L₁`, `x₁ - x₃ ∈ L₂` and `x₂ - x₁ ∈ L₃`. -/
theorem mem_radical_inertiaForm_iff (h₁ : σ.IsLagrangian L₁) (h₂ : σ.IsLagrangian L₂)
    (h₃ : σ.IsLagrangian L₃) {x : L₁ × L₂ × L₃} :
    x ∈ (σ.inertiaForm L₁ L₂ L₃).radical ↔
      (x.2.2 : V) - x.2.1 ∈ L₁ ∧ (x.1 : V) - x.2.2 ∈ L₂ ∧ (x.2.1 : V) - x.1 ∈ L₃ := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  rw [radical_eq_ker_polarBilin, LinearMap.mem_ker, LinearMap.ext_iff]
  simp only [polarBilin_apply_apply, LinearMap.zero_apply, polar_inertiaForm]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact isCoisotropic_iff_le.1 h₁.isCoisotropic
        (mem_orthogonal_iff'.2 fun y hy ↦ by simpa using h (⟨y, hy⟩, 0, 0))
    · exact isCoisotropic_iff_le.1 h₂.isCoisotropic
        (mem_orthogonal_iff'.2 fun y hy ↦ by simpa using h (0, ⟨y, hy⟩, 0))
    · exact isCoisotropic_iff_le.1 h₃.isCoisotropic
        (mem_orthogonal_iff'.2 fun y hy ↦ by simpa using h (0, 0, ⟨y, hy⟩))
  · rintro ⟨ha, hb, hc⟩ y
    simp only [h₁.symplecticForm_apply_eq_zero ha y.1.property,
      h₂.symplecticForm_apply_eq_zero hb y.2.1.property,
      h₃.symplecticForm_apply_eq_zero hc y.2.2.property, add_zero]

/-- The linear map `(a, b, c) ↦ (b + c, a + c, a + b)` from
`(L₂ ∩ L₃) × (L₃ ∩ L₁) × (L₁ ∩ L₂)` to `L₁ × L₂ × L₃`, which parametrizes the radical of the
inertia form of three Lagrangian subspaces. -/
private noncomputable def radicalParam (L₁ L₂ L₃ : Submodule ℝ V) :
    ↥(L₂ ⊓ L₃) × ↥(L₃ ⊓ L₁) × ↥(L₁ ⊓ L₂) →ₗ[ℝ] L₁ × L₂ × L₃ where
  toFun x := (⟨x.2.1 + x.2.2, L₁.add_mem (Submodule.mem_inf.mp x.2.1.property).2
      (Submodule.mem_inf.mp x.2.2.property).1⟩,
    ⟨x.1 + x.2.2, L₂.add_mem (Submodule.mem_inf.mp x.1.property).1
      (Submodule.mem_inf.mp x.2.2.property).2⟩,
    ⟨x.1 + x.2.1, L₃.add_mem (Submodule.mem_inf.mp x.1.property).2
      (Submodule.mem_inf.mp x.2.1.property).1⟩)
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add] <;> abel
  map_smul' c x := by
    ext <;> simp [smul_add]

/-- The three components of `radicalParam`. -/
private theorem radicalParam_apply (L₁ L₂ L₃ : Submodule ℝ V)
    (x : ↥(L₂ ⊓ L₃) × ↥(L₃ ⊓ L₁) × ↥(L₁ ⊓ L₂)) :
    (radicalParam L₁ L₂ L₃ x).1 = (x.2.1 : V) + x.2.2 ∧
      (radicalParam L₁ L₂ L₃ x).2.1 = (x.1 : V) + x.2.2 ∧
        (radicalParam L₁ L₂ L₃ x).2.2 = (x.1 : V) + x.2.1 :=
  ⟨rfl, rfl, rfl⟩

/-- `radicalParam` is injective, since `2` is invertible in `ℝ`. -/
private theorem radicalParam_injective (L₁ L₂ L₃ : Submodule ℝ V) :
    Function.Injective (radicalParam L₁ L₂ L₃) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨h₁, h₂, h₃⟩ := radicalParam_apply L₁ L₂ L₃ x
  rw [hx] at h₁ h₂ h₃
  simp only [Prod.fst_zero, Prod.snd_zero, Submodule.coe_zero] at h₁ h₂ h₃
  -- From `b + c = 0`, `a + c = 0` and `a + b = 0` we get `2 • a = 0`, hence `a = 0`.
  have ha : (2 : ℝ) • (x.1 : V) = 0 := by
    rw [two_smul]
    linear_combination (norm := module) h₁ - h₂ - h₃
  have ha' : (x.1 : V) = 0 := (smul_eq_zero.mp ha).resolve_left two_ne_zero
  have hb : (x.2.1 : V) = 0 := by rw [ha', zero_add] at h₃; exact h₃.symm
  have hc : (x.2.2 : V) = 0 := by rw [ha', zero_add] at h₂; exact h₂.symm
  ext <;> simp [ha', hb, hc]

/-- A triple `(x₁, x₂, x₃)` with `x₃ - x₂ ∈ L₁`, `x₁ - x₃ ∈ L₂` and `x₂ - x₁ ∈ L₃` is the image
under `radicalParam` of `½(x₂ + x₃ - x₁, x₃ + x₁ - x₂, x₁ + x₂ - x₃)`. -/
private theorem mem_range_radicalParam {x : L₁ × L₂ × L₃} (ha : (x.2.2 : V) - x.2.1 ∈ L₁)
    (hb : (x.1 : V) - x.2.2 ∈ L₂) (hc : (x.2.1 : V) - x.1 ∈ L₃) :
    x ∈ LinearMap.range (radicalParam L₁ L₂ L₃) := by
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, ⟨x₃, hx₃⟩⟩ := x
  simp only at ha hb hc
  have hA₂ : x₂ + x₃ - x₁ ∈ L₂ := by
    convert L₂.sub_mem hx₂ hb using 1
    abel
  have hA₃ : x₂ + x₃ - x₁ ∈ L₃ := by
    convert L₃.add_mem hx₃ hc using 1
    abel
  have hB₃ : x₃ + x₁ - x₂ ∈ L₃ := by
    convert L₃.sub_mem hx₃ hc using 1
    abel
  have hB₁ : x₃ + x₁ - x₂ ∈ L₁ := by
    convert L₁.add_mem hx₁ ha using 1
    abel
  have hC₁ : x₁ + x₂ - x₃ ∈ L₁ := by
    convert L₁.sub_mem hx₁ ha using 1
    abel
  have hC₂ : x₁ + x₂ - x₃ ∈ L₂ := by
    convert L₂.add_mem hx₂ hb using 1
    abel
  refine ⟨(⟨(2⁻¹ : ℝ) • (x₂ + x₃ - x₁), (L₂ ⊓ L₃).smul_mem _ ⟨hA₂, hA₃⟩⟩,
    ⟨(2⁻¹ : ℝ) • (x₃ + x₁ - x₂), (L₃ ⊓ L₁).smul_mem _ ⟨hB₃, hB₁⟩⟩,
    ⟨(2⁻¹ : ℝ) • (x₁ + x₂ - x₃), (L₁ ⊓ L₂).smul_mem _ ⟨hC₁, hC₂⟩⟩), ?_⟩
  ext
  · simp only [(radicalParam_apply L₁ L₂ L₃ _).1]
    module
  · simp only [(radicalParam_apply L₁ L₂ L₃ _).2.1]
    module
  · simp only [(radicalParam_apply L₁ L₂ L₃ _).2.2]
    module

/-- For Lagrangian `L₁, L₂, L₃`, the range of `radicalParam` is the radical of the inertia
form. -/
private theorem range_radicalParam (h₁ : σ.IsLagrangian L₁) (h₂ : σ.IsLagrangian L₂)
    (h₃ : σ.IsLagrangian L₃) :
    LinearMap.range (radicalParam L₁ L₂ L₃) = (σ.inertiaForm L₁ L₂ L₃).radical := by
  ext x
  rw [mem_radical_inertiaForm_iff h₁ h₂ h₃]
  refine ⟨?_, fun ⟨ha, hb, hc⟩ ↦ mem_range_radicalParam ha hb hc⟩
  rintro ⟨y, rfl⟩
  obtain ⟨e₁, e₂, e₃⟩ := radicalParam_apply L₁ L₂ L₃ y
  rw [e₁, e₂, e₃]
  refine ⟨?_, ?_, ?_⟩
  · convert L₁.sub_mem (Submodule.mem_inf.mp y.2.1.property).2
      (Submodule.mem_inf.mp y.2.2.property).1 using 1
    abel
  · convert L₂.sub_mem (Submodule.mem_inf.mp y.2.2.property).2
      (Submodule.mem_inf.mp y.1.property).1 using 1
    abel
  · convert L₃.sub_mem (Submodule.mem_inf.mp y.1.property).2
      (Submodule.mem_inf.mp y.2.1.property).1 using 1
    abel

/-- For Lagrangian `L₁, L₂, L₃`, the radical of the inertia form has dimension
`dim(L₂ ∩ L₃) + dim(L₃ ∩ L₁) + dim(L₁ ∩ L₂)`: the map `(a, b, c) ↦ (b + c, a + c, a + b)` is an
isomorphism from `(L₂ ∩ L₃) × (L₃ ∩ L₁) × (L₁ ∩ L₂)` onto it. -/
theorem finrank_radical_inertiaForm [FiniteDimensional ℝ V] (h₁ : σ.IsLagrangian L₁)
    (h₂ : σ.IsLagrangian L₂) (h₃ : σ.IsLagrangian L₃) :
    finrank ℝ (σ.inertiaForm L₁ L₂ L₃).radical =
      finrank ℝ ↥(L₂ ⊓ L₃) + finrank ℝ ↥(L₃ ⊓ L₁) + finrank ℝ ↥(L₁ ⊓ L₂) := by
  rw [← range_radicalParam h₁ h₂ h₃, LinearMap.finrank_range_of_inj (radicalParam_injective _ _ _),
    finrank_prod, finrank_prod, add_assoc]

variable (σ) in
/-- **Parity of the inertia index.** For Lagrangian subspaces `L₁, L₂, L₃` of a real symplectic
vector space of dimension `2n`,
`τ(L₁, L₂, L₃) ≡ n + dim(L₁ ∩ L₂) + dim(L₂ ∩ L₃) + dim(L₃ ∩ L₁) (mod 2)`. -/
theorem inertiaIndex_modEq [FiniteDimensional ℝ V] {n : ℕ} (hn : finrank ℝ V = 2 * n)
    (h₁ : σ.IsLagrangian L₁) (h₂ : σ.IsLagrangian L₂) (h₃ : σ.IsLagrangian L₃) :
    σ.inertiaIndex L₁ L₂ L₃ ≡ n + finrank ℝ ↥(L₁ ⊓ L₂) + finrank ℝ ↥(L₂ ⊓ L₃) +
      finrank ℝ ↥(L₃ ⊓ L₁) [ZMOD 2] := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := σ.inertiaForm L₁ L₂ L₃)
  rw [finrank_radical_inertiaForm h₁ h₂ h₃, finrank_prod, finrank_prod] at hsum
  have hL₁ := h₁.two_mul_finrank
  have hL₂ := h₂.two_mul_finrank
  have hL₃ := h₃.two_mul_finrank
  rw [Int.modEq_iff_dvd, inertiaIndex_def]
  omega

end Parity

/-! ### Changing the coefficients of the cyclic pairings -/

/-- Weighting the three cyclic pairings multiplies the inertia index by the sign of
the product of the weights. If one pairing is omitted, negating the variable shared
by the remaining two negates the whole form. Otherwise scaling each variable by the
weight of the opposite pairing makes all three coefficients equal. -/
theorem signature_eq_sign_mul_inertiaIndex {a b c : ℝ} {Q : QuadraticForm ℝ (L₁ × L₂ × L₃)}
    (hQ : ∀ x, Q x = a * σ x.1 x.2.1 + b * σ x.2.1 x.2.2 + c * σ x.2.2 x.1) :
    (sigPos Q : ℤ) - sigNeg Q =
      (SignType.sign (a * b * c) : ℤ) * σ.inertiaIndex L₁ L₂ L₃ := by
  by_cases h : a * b * c = 0
  · simp only [h, sign_zero, SignType.coe_zero, zero_mul]
    suffices sigNeg Q = sigPos Q by rw [this, sub_self]
    simp only [mul_eq_zero] at h
    rcases h with (rfl | rfl) | rfl
    · apply QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg Q
        ((LinearEquiv.refl ℝ L₁).prodCongr
          ((LinearEquiv.refl ℝ L₂).prodCongr (LinearEquiv.neg ℝ)))
      intro x
      simp [hQ]
      ring
    · apply QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg Q
        ((LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ (L₂ × L₃)))
      intro x
      simp [hQ]
      ring
    · apply QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg Q
        ((LinearEquiv.refl ℝ L₁).prodCongr
          ((LinearEquiv.neg ℝ).prodCongr (LinearEquiv.refl ℝ L₃)))
      intro x
      simp [hQ]
      ring
  obtain ⟨⟨ha, hb⟩, hc⟩ := (mul_ne_zero_iff.mp h).imp_left mul_ne_zero_iff.mp
  let e := (LinearEquiv.smulOfNeZero ℝ L₁ b hb).prodCongr
    ((LinearEquiv.smulOfNeZero ℝ L₂ c hc).prodCongr (LinearEquiv.smulOfNeZero ℝ L₃ a ha))
  have he : ((a * b * c) • σ.inertiaForm L₁ L₂ L₃).Equivalent Q := by
    refine ⟨⟨e, fun x ↦ ?_⟩⟩
    simp [e, hQ, map_smul, LinearMap.smul_apply]
    ring
  rw [← he.sigPos_eq, ← he.sigNeg_eq, inertiaIndex_def]
  rcases lt_or_gt_of_ne h with hn | hp
  · rw [QuadraticForm.sigPos_smul_of_neg _ hn, QuadraticForm.sigNeg_smul_of_neg _ hn]
    simp [sign_neg hn]
  · rw [QuadraticForm.sigPos_smul_of_pos _ hp, QuadraticForm.sigNeg_smul_of_pos _ hp]
    simp [sign_pos hp]

/-- Writing the last pairing in increasing order instead of cyclic order reverses
the signature. In particular this exchanges the signs for the two quadratic test graphs. -/
theorem signature_eq_neg_inertiaIndex_of_reverse_last {Q : QuadraticForm ℝ (L₁ × L₂ × L₃)}
    (hQ : ∀ x, Q x = σ x.1 x.2.1 + σ x.2.1 x.2.2 + σ x.1 x.2.2) :
    (sigPos Q : ℤ) - sigNeg Q = -σ.inertiaIndex L₁ L₂ L₃ := by
  have h := signature_eq_sign_mul_inertiaIndex (σ := σ) (Q := Q)
    (a := 1) (b := 1) (c := -1) (fun x ↦ by simp [hQ, σ.neg_eq])
  simpa using h

/-! ### A computed value -/

/-- If `σ(e₀, e₁) = 1`, then `τ(ℝe₀, ℝe₁, ℝ(e₀ + e₁)) = -1`: on `a e₀`, `b e₁`, `c (e₀ + e₁)` the
inertia form is `ab - bc - ca`, of signature `1 - 2`. This value fixes the sign convention of the
inertia index. -/
theorem inertiaIndex_span_singleton_add_eq_neg_one {e₀ e₁ : V} (h : σ e₀ e₁ = 1) :
    σ.inertiaIndex (ℝ ∙ e₀) (ℝ ∙ e₁) (ℝ ∙ (e₀ + e₁)) = -1 := by
  have h' : σ e₁ e₀ = -1 := by rw [← σ.neg_eq, h]
  rw [inertiaIndex_def]
  set q := σ.inertiaForm (ℝ ∙ e₀) (ℝ ∙ e₁) (ℝ ∙ (e₀ + e₁))
  -- The point `(a e₀, b e₁, c (e₀ + e₁))` and the value of `q` there.
  let u : ℝ → ℝ → ℝ → (ℝ ∙ e₀) × (ℝ ∙ e₁) × (ℝ ∙ (e₀ + e₁)) := fun a b c ↦
    (⟨a • e₀, Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e₀)⟩,
      ⟨b • e₁, Submodule.smul_mem _ b (Submodule.mem_span_singleton_self e₁)⟩,
      ⟨c • (e₀ + e₁), Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩)
  have hq : ∀ a b c, q (u a b c) = a * b - b * c - c * a := by
    intro a b c
    simp only [q, u, inertiaForm_apply, map_smul, map_add, LinearMap.smul_apply,
      LinearMap.add_apply, smul_eq_mul, self_eq_zero, h, h']
    ring
  have hne₀ : e₀ ≠ 0 := by rintro rfl; simp at h
  have hne₁ : e₁ ≠ 0 := by rintro rfl; simp at h
  have hne₂ : e₀ + e₁ ≠ 0 := by
    intro h0
    have : σ (e₀ + e₁) e₁ = 1 := by
      simp only [map_add, LinearMap.add_apply, self_eq_zero, h, add_zero]
    rw [h0] at this
    simp at this
  have hdim : finrank ℝ ((ℝ ∙ e₀) × (ℝ ∙ e₁) × (ℝ ∙ (e₀ + e₁))) = 3 := by
    rw [finrank_prod, finrank_prod, finrank_span_singleton hne₀, finrank_span_singleton hne₁,
      finrank_span_singleton hne₂]
  -- `(1, 1, -1)` has positive square, and `(1, -1, 0)`, `(1, 1, 2)` are orthogonal of negative
  -- square, so `sigPos q ≥ 1` and `sigNeg q ≥ 2`; the indices add up to at most `3`.
  have hpos : 1 ≤ sigPos q := by
    simpa using QuadraticForm.card_le_sigPos_of_isOrthoᵢ (Q := q) (v := fun _ : Fin 1 ↦ u 1 1 (-1))
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) fun _ ↦ by rw [hq]; norm_num
  have hneg : 2 ≤ sigNeg q := by
    have horth : polar q (u 1 (-1) 0) (u 1 1 2) = 0 := by
      simp only [q, u, polar_inertiaForm, map_smul, map_add, map_sub, map_neg,
        LinearMap.sub_apply, LinearMap.neg_apply,
        smul_eq_mul, self_eq_zero, h, h', zero_smul, sub_zero, zero_sub, neg_smul, one_smul]
      ring
    simpa using QuadraticForm.card_le_sigNeg_of_isOrthoᵢ (Q := q)
      (v := ![u 1 (-1) 0, u 1 1 2])
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simpa [Function.onFun] using horth
        · simpa [Function.onFun, polar_comm q (u 1 1 2)] using horth
        · exact absurd rfl hij)
      fun i ↦ by fin_cases i <;> norm_num [hq]
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := q)
  rw [hdim] at hsum
  omega

end SymplecticForm

end TauCeti
