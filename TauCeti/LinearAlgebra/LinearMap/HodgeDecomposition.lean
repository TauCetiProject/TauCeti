/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.GroupInverse
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# The algebraic Hodge decomposition of a complex with a Laplacian

Let `M₁ --P--> M₂ --Q--> M₃` be linear maps, with maps `P' : M₂ → M₁` and `Q' : M₃ → M₂` going
back, and let `Δ = P P' + Q' Q` be the Laplacian at `M₂`. This file isolates the linear algebra
behind the Hodge theory of an elliptic complex, where `P'` and `Q'` are formal adjoints of `P` and
`Q`: the analytic input is that every element of `M₂` is `Δ w + h` for some `w` and some harmonic
`h ∈ ker P' ⊓ ker Q`, that the range of `P` meets `ker P'` trivially and that the range of `Q'`
meets `ker Q` trivially.

From the first assumption alone, expanding `Δ w = P (P' w) + Q' (Q w)` gives the Hodge splitting
`M₂ = range P + (ker P' ⊓ ker Q) + range Q'`
(`LinearMap.range_sup_ker_inf_ker_sup_range_eq_top_of_codisjoint`). When moreover `Q ∘ P = 0`,
the summand `Q' (Q w)` of an element killed by `Q` lies in `range Q' ⊓ ker Q`, so it vanishes:
`ker Q = range P ⊔ (ker P' ⊓ ker Q)`
(`LinearMap.ker_eq_range_sup_ker_inf_ker_of_codisjoint`), and inside `ker Q` this sum is direct
(`LinearMap.isCompl_comap_range_comap_ker_inf_ker_of_codisjoint`). Hence the cohomology
`ker Q ⧸ range P` is isomorphic to the space of harmonic elements
(`LinearMap.kerQuotientRangeEquivOfCodisjoint`).

If the range and the kernel of `Δ` are complementary, its group inverse `G = Δ^#`
(`LinearMap.groupInverse`) chooses primitives. Write `Π` for the projection onto `ker Δ` along
`range Δ`. When `Q ∘ P = 0`, the range of `Q'` meets `ker Q` trivially and `ker Δ ≤ ker Q`, every
`x ∈ ker Q` satisfies `P (P' (G x)) = x - Π x`
(`LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_ker`). If moreover the range of `P` meets
`ker P'` trivially and `ker Δ ≤ ker P'`, then `Π` vanishes on the range of `P`, so `P' (G x)` is a
primitive of every `x` in the range of `P`
(`LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_range`); when also the range of `P'`
meets `ker P` trivially, it is the only primitive in the range of `P'`
(`LinearMap.apply_groupInverse_comp_add_comp_apply_of_mem_range`).

The same arguments split `M₂` by a pair `P : M₁ → M₂`, `P' : M₂ → M₁` such that the range and the
kernel of `P' ∘ P` span `M₁`, as for a formally self-adjoint elliptic operator `P' ∘ P` with `P`
itself not elliptic. If the range of `P` meets `ker P'` trivially, then `ker (P' ∘ P) = ker P`
(`LinearMap.ker_comp_eq_ker_of_disjoint`); if moreover the range of `P'` meets `ker P` trivially,
then `range P' ≤ range (P' ∘ P)` (`LinearMap.range_le_range_comp_of_codisjoint`), and hence
`M₂ = range P ⊕ ker P'` (`LinearMap.codisjoint_range_ker_of_range_le_range_comp`,
`LinearMap.isCompl_range_ker_of_codisjoint`).

## Main results

* `LinearMap.range_sup_ker_inf_ker_sup_range_eq_top_of_codisjoint`: the Hodge splitting.
* `LinearMap.ker_eq_range_sup_ker_inf_ker_of_codisjoint`: closed elements are exact up to harmonic
  ones.
* `LinearMap.kerQuotientRangeEquivOfCodisjoint`: the cohomology `ker Q ⧸ range P` is isomorphic to
  the space of harmonic elements, with `LinearMap.kerQuotientRangeEquivOfCodisjoint_symm_apply`
  and `LinearMap.sub_kerQuotientRangeEquivOfCodisjoint_mk_mem_range`.
* `LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_ker`,
  `LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_range`,
  `LinearMap.apply_groupInverse_comp_add_comp_apply_of_mem_range`: the primitives chosen by the
  group inverse of the Laplacian.
* `LinearMap.isCompl_range_ker_of_codisjoint`: the splitting `M₂ = range P ⊕ ker P'` when the
  range and the kernel of `P' ∘ P` span.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §7, pp. 520–522 (elliptic complexes, their Laplacians and finite cohomology).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94, §6.10
  (the Green operator).
-/

public section

namespace LinearMap

variable {R M₁ M₂ M₃ : Type*} [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₃] [Module R M₃] {P : M₁ →ₗ[R] M₂} {P' : M₂ →ₗ[R] M₁}
  {Q : M₂ →ₗ[R] M₃} {Q' : M₃ →ₗ[R] M₂}

/-- **The Hodge splitting.** If every element of `M₂` is `(P P' + Q' Q) w + h` with
`h ∈ ker P' ⊓ ker Q`, then `M₂ = range P + (ker P' ⊓ ker Q) + range Q'`. -/
theorem range_sup_ker_inf_ker_sup_range_eq_top_of_codisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q)) :
    range P ⊔ (ker P' ⊓ ker Q) ⊔ range Q' = ⊤ := by
  refine eq_top_iff.2 fun f _ ↦ ?_
  -- Write `f = Δ w + h` with `h` harmonic and expand `Δ w = P (P' w) + Q' (Q w)`.
  obtain ⟨_, ⟨w, rfl⟩, h, hh, rfl⟩ :=
    Submodule.mem_sup.1 (codisjoint_iff.1 hΔ ▸ Submodule.mem_top (x := f))
  rw [LinearMap.add_apply, add_right_comm]
  exact add_mem (Submodule.mem_sup_left (Submodule.add_mem_sup ⟨_, rfl⟩ hh))
    (Submodule.mem_sup_right ⟨_, rfl⟩)

/-- **Closed elements are exact up to harmonic ones.** If every element of `M₂` is
`(P P' + Q' Q) w + h` with `h ∈ ker P' ⊓ ker Q`, the range of `Q'` meets `ker Q` trivially and
`Q ∘ P = 0`, then `ker Q = range P ⊔ (ker P' ⊓ ker Q)`. -/
theorem ker_eq_range_sup_ker_inf_ker_of_codisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0) :
    ker Q = range P ⊔ (ker P' ⊓ ker Q) := by
  refine le_antisymm (fun f hf ↦ ?_) (sup_le (range_le_ker_iff.2 hQP) inf_le_right)
  obtain ⟨_, ⟨w, rfl⟩, h, hh, hwh⟩ :=
    Submodule.mem_sup.1 (codisjoint_iff.1 hΔ ▸ Submodule.mem_top (x := f))
  -- `Q' (Q w) = f - P (P' w) - h` lies in the range of `Q'` and in `ker Q`, so it vanishes.
  have hQw : Q' (Q w) = 0 := by
    refine Submodule.disjoint_def.1 hQ _ ⟨_, rfl⟩ ?_
    have hQPw : Q (P (P' w)) = 0 := by simpa using LinearMap.congr_fun hQP (P' w)
    have hf' : Q f = 0 := mem_ker.1 hf
    rw [← hwh] at hf'
    simpa [mem_ker, hQPw, mem_ker.1 (Submodule.mem_inf.1 hh).2] using hf'
  rw [← hwh, LinearMap.add_apply, comp_apply, comp_apply, hQw, add_zero]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ hh

/-- Under the hypotheses of `LinearMap.ker_eq_range_sup_ker_inf_ker_of_codisjoint`, if moreover
the range of `P` meets `ker P'` trivially, then inside `ker Q` the range of `P` and the harmonic
elements `ker P' ⊓ ker Q` are complementary. -/
theorem isCompl_comap_range_comap_ker_inf_ker_of_codisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0) :
    IsCompl ((range P).comap (ker Q).subtype) ((ker P' ⊓ ker Q).comap (ker Q).subtype) := by
  refine Submodule.isCompl_comap_subtype_iff.2
    ⟨hP.mono inf_le_right (inf_le_right.trans inf_le_left), ?_⟩
  rw [inf_eq_right.2 (range_le_ker_iff.2 hQP), inf_eq_right.2 inf_le_right]
  exact (ker_eq_range_sup_ker_inf_ker_of_codisjoint hΔ hQ hQP).le

/-- **The cohomology is represented by harmonic elements.** Under the hypotheses of
`LinearMap.isCompl_comap_range_comap_ker_inf_ker_of_codisjoint`, the cohomology `ker Q ⧸ range P`
is isomorphic to the space `ker P' ⊓ ker Q` of harmonic elements. The inverse sends a harmonic
element to its class (`LinearMap.kerQuotientRangeEquivOfCodisjoint_symm_apply`). -/
noncomputable def kerQuotientRangeEquivOfCodisjoint
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0) :
    (ker Q ⧸ (range P).comap (ker Q).subtype) ≃ₗ[R] ↥(ker P' ⊓ ker Q) :=
  (Submodule.quotientEquivOfIsCompl _ _
    (isCompl_comap_range_comap_ker_inf_ker_of_codisjoint hΔ hP hQ hQP)).trans
    (Submodule.comapSubtypeEquivOfLe inf_le_right)

/-- The isomorphism `LinearMap.kerQuotientRangeEquivOfCodisjoint` sends the class of a harmonic
element to itself: its inverse sends `h ∈ ker P' ⊓ ker Q` to the class of `h` in
`ker Q ⧸ range P`. -/
@[simp]
theorem kerQuotientRangeEquivOfCodisjoint_symm_apply
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0)
    (h : ↥(ker P' ⊓ ker Q)) :
    (kerQuotientRangeEquivOfCodisjoint hΔ hP hQ hQP).symm h =
      Submodule.Quotient.mk ⟨h, (Submodule.mem_inf.1 h.property).2⟩ := by
  rw [kerQuotientRangeEquivOfCodisjoint, LinearEquiv.symm_trans_apply,
    Submodule.quotientEquivOfIsCompl_symm_apply, Submodule.comapSubtypeEquivOfLe_symm_apply]

/-- **The harmonic representative of a cohomology class.** The isomorphism
`LinearMap.kerQuotientRangeEquivOfCodisjoint` sends the class of `f ∈ ker Q` to a harmonic element
differing from `f` by an element of the range of `P`. -/
theorem sub_kerQuotientRangeEquivOfCodisjoint_mk_mem_range
    (hΔ : Codisjoint (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker P' ⊓ ker Q))
    (hP : Disjoint (range P) (ker P')) (hQ : Disjoint (range Q') (ker Q)) (hQP : Q ∘ₗ P = 0)
    (f : ker Q) :
    (f : M₂) - (kerQuotientRangeEquivOfCodisjoint hΔ hP hQ hQP (Submodule.Quotient.mk f) : M₂) ∈
      range P := by
  have h := (kerQuotientRangeEquivOfCodisjoint hΔ hP hQ hQP).symm_apply_apply
    (Submodule.Quotient.mk f)
  rw [kerQuotientRangeEquivOfCodisjoint_symm_apply, eq_comm, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub] at h
  exact h

/-! ### The group inverse of the Laplacian -/

/-- **The group inverse of the Laplacian of a complex chooses primitives.** Let the range and the
kernel of the Laplacian `Δ = P P' + Q' Q` be complementary, and let `Q ∘ P = 0`. If the range of
`Q'` meets the kernel of `Q` trivially and the kernel of `Δ` is killed by `Q`, then every `x` with
`Q x = 0` satisfies `P (P' (Δ^# x)) = x - Π x`, for the group inverse `Δ^#`
(`LinearMap.groupInverse`) and the projection `Π` onto `ker Δ` along `range Δ`. -/
theorem apply_apply_groupInverse_comp_add_comp_of_mem_ker
    (h : IsCompl (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker (P ∘ₗ P' + Q' ∘ₗ Q))) (hQP : Q ∘ₗ P = 0)
    (hQ' : Disjoint (range Q') (ker Q)) (hker : ker (P ∘ₗ P' + Q' ∘ₗ Q) ≤ ker Q) {x : M₂}
    (hx : x ∈ ker Q) :
    P (P' ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h x)) =
      x - (ker (P ∘ₗ P' + Q' ∘ₗ Q)).projection (range (P ∘ₗ P' + Q' ∘ₗ Q)) h.symm x := by
  set y := (P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h x
  have hy := apply_groupInverse_apply h x
  rw [LinearMap.add_apply, comp_apply, comp_apply] at hy
  -- `Q' (Q y) = x - Π x - P (P' y)` is killed by `Q`, so it vanishes.
  have hQy : Q' (Q y) = 0 := by
    refine Submodule.disjoint_def.1 hQ' _ (mem_range_self Q' _) ?_
    rw [eq_sub_of_add_eq' hy, mem_ker, map_sub, map_sub, mem_ker.1 hx,
      mem_ker.1 (hker (Submodule.projection_apply_mem h.symm x)), ← comp_apply Q P, hQP,
      LinearMap.zero_apply, sub_self, sub_zero]
  rw [← hy, hQy, add_zero]

/-- **The group inverse of the Laplacian chooses primitives of exact elements.** Under the
hypotheses of `LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_ker`, if moreover the range
of `P` meets the kernel of `P'` trivially and the kernel of `Δ = P P' + Q' Q` is killed by `P'`,
then every `x` in the range of `P` satisfies `P (P' (Δ^# x)) = x`: `P' (Δ^# x)` is a primitive of
`x`. -/
theorem apply_apply_groupInverse_comp_add_comp_of_mem_range
    (h : IsCompl (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker (P ∘ₗ P' + Q' ∘ₗ Q))) (hQP : Q ∘ₗ P = 0)
    (hP : Disjoint (range P) (ker P')) (hQ' : Disjoint (range Q') (ker Q))
    (hker : ker (P ∘ₗ P' + Q' ∘ₗ Q) ≤ ker P' ⊓ ker Q) {x : M₂} (hx : x ∈ range P) :
    P (P' ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h x)) = x := by
  obtain ⟨u, rfl⟩ := hx
  have hprim := apply_apply_groupInverse_comp_add_comp_of_mem_ker h hQP hQ'
    (hker.trans inf_le_right) (range_le_ker_iff.2 hQP (mem_range_self P u))
  -- The harmonic part `Π (P u) = P (u - P' (Δ^# (P u)))` lies in the range of `P` and is killed by
  -- `P'`, so it vanishes.
  have hharm :
      (ker (P ∘ₗ P' + Q' ∘ₗ Q)).projection (range (P ∘ₗ P' + Q' ∘ₗ Q)) h.symm (P u) = 0 := by
    refine Submodule.disjoint_def.1 hP _ ⟨u - P' ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h (P u)), ?_⟩
      (hker (Submodule.projection_apply_mem h.symm (P u))).1
    rw [map_sub, hprim, sub_sub_cancel]
  rw [hprim, hharm, sub_zero]

/-- **Uniqueness of the primitive.** Under the hypotheses of
`LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_range`, if moreover the range of `P'`
meets the kernel of `P` trivially, then `P' (Δ^# (P u))` is the only primitive of `P u` in the
range of `P'`: every `u` in the range of `P'` satisfies `P' (Δ^# (P u)) = u`. -/
theorem apply_groupInverse_comp_add_comp_apply_of_mem_range
    (h : IsCompl (range (P ∘ₗ P' + Q' ∘ₗ Q)) (ker (P ∘ₗ P' + Q' ∘ₗ Q))) (hQP : Q ∘ₗ P = 0)
    (hP : Disjoint (range P) (ker P')) (hP' : Disjoint (range P') (ker P))
    (hQ' : Disjoint (range Q') (ker Q)) (hker : ker (P ∘ₗ P' + Q' ∘ₗ Q) ≤ ker P' ⊓ ker Q) {u : M₁}
    (hu : u ∈ range P') :
    P' ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h (P u)) = u := by
  have hprim := apply_apply_groupInverse_comp_add_comp_of_mem_range h hQP hP hQ' hker
    (mem_range_self P u)
  -- The difference of the two primitives lies in the range of `P'` and is killed by `P`.
  rw [← sub_eq_zero]
  refine Submodule.disjoint_def.1 hP' _ (sub_mem (mem_range_self P' _) hu) ?_
  rw [mem_ker, map_sub, hprim, sub_self]

/-! ### Splittings from a composite -/

/-- If the range of `f` meets the kernel of `g` trivially, then `g ∘ f` has the kernel of `f`. -/
theorem ker_comp_eq_ker_of_disjoint {R₁ R₂ R₃ N₁ N₂ N₃ : Type*} [Semiring R₁] [Semiring R₂]
    [Semiring R₃] [AddCommMonoid N₁] [Module R₁ N₁] [AddCommMonoid N₂] [Module R₂ N₂]
    [AddCommMonoid N₃] [Module R₃ N₃] {σ₁₂ : R₁ →+* R₂} [RingHomSurjective σ₁₂] {σ₂₃ : R₂ →+* R₃}
    {σ₁₃ : R₁ →+* R₃} [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] {f : N₁ →ₛₗ[σ₁₂] N₂} {g : N₂ →ₛₗ[σ₂₃] N₃}
    (h : Disjoint (range f) (ker g)) :
    ker (g.comp f : N₁ →ₛₗ[σ₁₃] N₃) = ker f :=
  le_antisymm (fun v hv ↦ Submodule.disjoint_def.1 h (f v) ⟨v, rfl⟩ hv) (ker_le_ker_comp f g)

/-- If the range of `Q` is contained in that of `Q ∘ P`, then the range of `P` and the kernel of
`Q` span: `w = P v + (w - P v)` for `Q w = Q (P v)`. -/
theorem codisjoint_range_ker_of_range_le_range_comp (h : range Q ≤ range (Q ∘ₗ P)) :
    Codisjoint (range P) (ker Q) := by
  refine codisjoint_iff.2 (eq_top_iff.2 fun w _ ↦ ?_)
  obtain ⟨v, hv⟩ := h ⟨w, rfl⟩
  exact Submodule.mem_sup.2 ⟨P v, ⟨v, rfl⟩, w - P v,
    by rw [mem_ker, map_sub, ← hv, comp_apply, sub_self], add_sub_cancel _ _⟩

/-- If the range and the kernel of `P' ∘ P` span, the range of `P` meets the kernel of `P'`
trivially and the range of `P'` meets the kernel of `P` trivially, then the range of `P'` is
contained in that of `P' ∘ P`. -/
theorem range_le_range_comp_of_codisjoint (hc : Codisjoint (range (P' ∘ₗ P)) (ker (P' ∘ₗ P)))
    (hP : Disjoint (range P) (ker P')) (hP' : Disjoint (range P') (ker P)) :
    range P' ≤ range (P' ∘ₗ P) := by
  rintro _ ⟨w, rfl⟩
  -- `P' w = P' P v + z` with `P z = 0`, and `z = P' (w - P v)` lies in the range of `P'`.
  obtain ⟨_, ⟨v, rfl⟩, z, hz, hvz⟩ :=
    Submodule.mem_sup.1 (codisjoint_iff.1 hc ▸ Submodule.mem_top (x := P' w))
  have hz0 : z = 0 := Submodule.disjoint_def.1 hP' z
    ⟨w - P v, by rw [map_sub, ← hvz, comp_apply, add_sub_cancel_left]⟩
    (ker_comp_eq_ker_of_disjoint hP ▸ hz)
  exact ⟨v, by rw [← hvz, hz0, add_zero]⟩

/-- **The splitting `M₂ = range P ⊕ ker P'`.** If the range and the kernel of `P' ∘ P` span, the
range of `P` meets the kernel of `P'` trivially and the range of `P'` meets the kernel of `P`
trivially, then the range of `P` and the kernel of `P'` are complementary. -/
theorem isCompl_range_ker_of_codisjoint (hc : Codisjoint (range (P' ∘ₗ P)) (ker (P' ∘ₗ P)))
    (hP : Disjoint (range P) (ker P')) (hP' : Disjoint (range P') (ker P)) :
    IsCompl (range P) (ker P') :=
  ⟨hP, codisjoint_range_ker_of_range_le_range_comp (range_le_range_comp_of_codisjoint hc hP hP')⟩

end LinearMap
