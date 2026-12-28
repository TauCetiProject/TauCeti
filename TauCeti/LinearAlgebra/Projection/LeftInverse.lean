/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.LinearAlgebra.LinearMap.Comp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The projection attached to a left inverse

Let `φ : N →ₗ[R] M` and `ψ : M →ₗ[R] N` be linear maps with `ψ ∘ₗ φ = id`. Then `φ ∘ₗ ψ` is an
idempotent endomorphism of `M` with range `range φ` and kernel `ker ψ`, and `id - φ ∘ₗ ψ` is the
complementary idempotent, with range `ker ψ` and kernel `range φ`. Hence
`M = range φ ⊕ ker ψ`, and every `x : M` decomposes uniquely as
`x = φ (ψ x) + (x - φ (ψ x))`: the two idempotents are Mathlib's projections
`Submodule.projection` onto each summand along the other. Mathlib's
`LinearMap.ker_eq_range_of_comp_eq_id` and `LinearMap.range_eq_ker_of_leftInverse` already
identify `ker ψ` with the range of `id - φ ∘ₗ ψ` and `range φ` with the kernel of `φ ∘ₗ ψ - id`.

If the composite instead acts by a unit `q`, the projection onto `ker ψ` subtracts
`q⁻¹ • φ (ψ x)` from `x`. This pointwise formula also works over a noncommutative ring.

The motivating case is the operator `ψ` of a module over a ring of Laurent series in `(φ, Γ)`-module
theory, a left inverse of the Frobenius `φ`. Then `id - φ ∘ₗ ψ` is the projector onto the
`ψ`-zero part `M^{ψ = 0} = ker ψ`, and `M = φ(M) ⊕ M^{ψ = 0}`. The two maps may have different
sources and targets, as for the Frobenius between modules over two annuli, `[s, r]` and
`[s / p, r / p]`.

When `φ` and `ψ` are endomorphisms, `id - φ` carries the `ψ`-fixed vectors `ψ.fixedSubmodule`
into `ker ψ`, since `ψ (x - φ x) = ψ x - x`. The kernel of this restriction consists of the
vectors fixed by both `φ` and `ψ`. It need not be surjective: on a polynomial ring `R[X]` with
`φ` multiplication by `X` and `ψ = Polynomial.divX`, the only `ψ`-fixed polynomial is `0`, while
`ker ψ` consists of the constants (`TauCeti.DivXLeftInverse.not_surjective_fixedSubmoduleToKer`).
On `R[X]` with `φ = Polynomial.expand R 3` and `ψ = Polynomial.contract 3`, the variable `X`
lies in `ker ψ` but is not `x - φ x` for any `ψ`-fixed `x`
(`TauCeti.ExpandContractLeftInverse.exists_not_surjective_fixedSubmoduleToKer`). Both examples
are in `TauCeti.Examples.LinearAlgebra.Projection.LeftInverse`.

## Main definitions

* `LinearMap.fixedSubmoduleToKer`: for endomorphisms with `ψ ∘ₗ φ = id`, the map `id - φ` from
  the `ψ`-fixed vectors to `ker ψ`.

## Main results

* `LinearMap.isIdempotentElem_comp_of_comp_eq_id`: `φ ∘ₗ ψ` is idempotent.
* `LinearMap.isIdempotentElem_id_sub_comp_of_comp_eq_id`: `id - φ ∘ₗ ψ` is idempotent, the
  complement of the idempotent `φ ∘ₗ ψ` of `LinearMap.isIdempotentElem_comp_of_comp_eq_id`.
* `LinearMap.comp_id_sub_comp_of_comp_eq_id` and `LinearMap.id_sub_comp_comp_of_comp_eq_id`:
  `ψ ∘ₗ (id - φ ∘ₗ ψ) = 0` and `(id - φ ∘ₗ ψ) ∘ₗ φ = 0`.
* `LinearMap.range_comp_of_comp_eq_id` and `LinearMap.ker_comp_of_comp_eq_id`: the range of
  `φ ∘ₗ ψ` is `range φ` and its kernel is `ker ψ`.
* `Submodule.comap_subtype_le_map_inf_of_le`: for `Z ≤ A` and a left inverse `p` of the inclusion
  of `Z`, the part of a submodule `N` lying in `Z` lies in `p (N ∩ A)`.
* `LinearMap.projection_ker_range_apply_of_comp_eq_smul` computes the kernel component
  in the ambient module when the composite acts by a unit.
* `LinearMap.projection_range_ker_of_comp_eq_id` and
  `LinearMap.projection_ker_range_of_comp_eq_id`: the projections of this decomposition are
  `φ ∘ₗ ψ` and `id - φ ∘ₗ ψ`.
* `LinearMap.exists_linearEquiv_comp_eq_of_comp_eq_id`: over a division ring and on a
  finite-dimensional `M`, two pairs `ψᵢ ∘ₗ φᵢ = id` are conjugate by an automorphism of `M`.
* `LinearMap.id_sub_apply_mem_ker_of_mem_fixedSubmodule`: for endomorphisms, `id - φ` maps the
  `ψ`-fixed vectors into `ker ψ`.
* `LinearMap.ker_fixedSubmoduleToKer` and `LinearMap.map_ker_fixedSubmoduleToKer`: the kernel of
  `LinearMap.fixedSubmoduleToKer` consists of the `ψ`-fixed vectors also fixed by `φ`; viewed in
  `M`, it is `φ.fixedSubmodule ⊓ ψ.fixedSubmodule`.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  (φ, Γ)-modules*, J. Amer. Math. Soc. 27 (2014), Definition 2.2.6 and §4.2.
-/

public section

namespace LinearMap

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {φ : N →ₗ[R] M} {ψ : M →ₗ[R] N}

/-- If `ψ ∘ₗ φ = id`, then `φ ∘ₗ ψ` is an idempotent of `Module.End R M`: the idempotent attached
to the retract `N` of `M`, with inclusion `φ` and retraction `ψ`. -/
theorem isIdempotentElem_comp_of_comp_eq_id (h : ψ ∘ₗ φ = id) :
    IsIdempotentElem (φ ∘ₗ ψ : Module.End R M) := by
  unfold IsIdempotentElem
  ext x
  simp [← comp_apply ψ φ, h]

/-- If `ψ ∘ₗ φ = id`, the range of `φ ∘ₗ ψ` is the range of `φ`. -/
theorem range_comp_of_comp_eq_id (h : ψ ∘ₗ φ = id) : range (φ ∘ₗ ψ) = range φ :=
  range_comp_of_range_eq_top _ (range_eq_top.2 (surjective_of_comp_eq_id φ ψ h))

/-- If `ψ ∘ₗ φ = id`, the kernel of `φ ∘ₗ ψ` is the kernel of `ψ`. -/
theorem ker_comp_of_comp_eq_id (h : ψ ∘ₗ φ = id) : ker (φ ∘ₗ ψ) = ker ψ :=
  ker_comp_of_ker_eq_bot _ (ker_eq_bot_of_injective (injective_of_comp_eq_id φ ψ h))

/-- For submodules `Z ≤ A` over `K`, a `K`-linear left inverse `p : V → Z` of the inclusion of `Z`
(`p z = z` on `Z`), and a submodule `N` over a scalar ring `S` acting through `K`, the part
`N ∩ Z` of `N` lying in `Z` lies in the image `p (N ∩ A)`. For `A = ⊤` and `p` a projection this
is `Submodule.comap_subtype_le_map_projectionOnto`. -/
theorem _root_.Submodule.comap_subtype_le_map_inf_of_le {S K V : Type*} [Semiring S] [Semiring K]
    [AddCommMonoid V] [Module K V] [Module S K] [Module S V] [IsScalarTower S K V]
    {Z A : Submodule K V} (hZA : Z ≤ A) (p : V →ₗ[K] Z) (hp : ∀ z : Z, p z = z)
    (N : Submodule S V) :
    N.comap (Z.subtype.restrictScalars S) ≤ (N ⊓ A.restrictScalars S).map (p.restrictScalars S) :=
  fun z hz ↦ ⟨z, ⟨hz, hZA z.property⟩, hp z⟩

end Semiring

section AddCommGroup

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

section LeftInverse

variable {φ : N →ₗ[R] M} {ψ : M →ₗ[R] N}

/-- If `ψ ∘ₗ φ = id`, then `id - φ ∘ₗ ψ` is idempotent. -/
theorem isIdempotentElem_id_sub_comp_of_comp_eq_id (h : ψ ∘ₗ φ = id) :
    IsIdempotentElem (id - φ ∘ₗ ψ) :=
  (isIdempotentElem_comp_of_comp_eq_id h).one_sub

/-- If `ψ ∘ₗ φ = id`, then `ψ` kills the range of `id - φ ∘ₗ ψ`. -/
theorem comp_id_sub_comp_of_comp_eq_id (h : ψ ∘ₗ φ = id) : ψ ∘ₗ (id - φ ∘ₗ ψ) = 0 := by
  rw [comp_sub, comp_id, ← comp_assoc, h, id_comp, sub_self]

/-- If `ψ ∘ₗ φ = id`, then `id - φ ∘ₗ ψ` kills the range of `φ`. -/
theorem id_sub_comp_comp_of_comp_eq_id (h : ψ ∘ₗ φ = id) : (id - φ ∘ₗ ψ) ∘ₗ φ = 0 := by
  rw [sub_comp, id_comp, comp_assoc, h, comp_id, sub_self]

end LeftInverse

section Endomorphism

variable {φ ψ : Module.End R M}

/-- If `ψ ∘ₗ φ = id`, then `id - φ` maps the `ψ`-fixed vectors into the kernel of `ψ`. -/
theorem id_sub_apply_mem_ker_of_mem_fixedSubmodule (h : ψ ∘ₗ φ = id) {x : M}
    (hx : x ∈ ψ.fixedSubmodule) : (id - φ : Module.End R M) x ∈ ker ψ := by
  rw [mem_fixedSubmodule_iff] at hx
  simpa [hx, sub_eq_zero] using congr($h x).symm

/-- If `ψ ∘ₗ φ = id`, the map `id - φ` from the `ψ`-fixed vectors to the kernel of `ψ`. -/
def fixedSubmoduleToKer (h : ψ ∘ₗ φ = id) : ψ.fixedSubmodule →ₗ[R] ker ψ :=
  (id - φ : Module.End R M).restrict fun _ ↦ id_sub_apply_mem_ker_of_mem_fixedSubmodule h

/-- `LinearMap.fixedSubmoduleToKer` sends a `ψ`-fixed vector `x` to `x - φ x`. -/
@[simp]
theorem coe_fixedSubmoduleToKer_apply (h : ψ ∘ₗ φ = id) (x : ψ.fixedSubmodule) :
    (fixedSubmoduleToKer h x : M) = x - φ x :=
  (rfl)

/-- If `ψ ∘ₗ φ = id`, the kernel of `id - φ` on the `ψ`-fixed vectors consists of the `ψ`-fixed
vectors that are also fixed by `φ`. -/
theorem ker_fixedSubmoduleToKer (h : ψ ∘ₗ φ = id) :
    ker (fixedSubmoduleToKer h) = φ.fixedSubmodule.comap ψ.fixedSubmodule.subtype := by
  ext x
  simp [← Submodule.coe_eq_zero, sub_eq_zero, eq_comm (a := (x : M))]

/-- If `ψ ∘ₗ φ = id`, the kernel of `id - φ` on the `ψ`-fixed vectors, viewed in `M`, is the
submodule of vectors fixed by both `φ` and `ψ`. -/
theorem map_ker_fixedSubmoduleToKer (h : ψ ∘ₗ φ = id) :
    (ker (fixedSubmoduleToKer h)).map ψ.fixedSubmodule.subtype =
      φ.fixedSubmodule ⊓ ψ.fixedSubmodule := by
  rw [ker_fixedSubmoduleToKer h, Submodule.map_comap_subtype, inf_comm]

end Endomorphism

end AddCommGroup

section Ring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {φ : N →ₗ[R] M} {ψ : M →ₗ[R] N}

/-- If `ψ ∘ₗ φ = id`, the projection onto `range φ` along `ker ψ` is `φ ∘ₗ ψ`. -/
theorem projection_range_ker_of_comp_eq_id (h : ψ ∘ₗ φ = id) :
    (range φ).projection (ker ψ) (isCompl_range_ker_of_leftInverse (LinearMap.congr_fun h)) =
      φ ∘ₗ ψ :=
  IsIdempotentElem.ext (Submodule.isIdempotentElem_projection _)
    (isIdempotentElem_comp_of_comp_eq_id h)
    ⟨by rw [Submodule.range_projection, range_comp_of_comp_eq_id h],
      by rw [Submodule.ker_projection, ker_comp_of_comp_eq_id h]⟩

/-- If `ψ ∘ₗ φ = id`, the projection onto `ker ψ` along `range φ` is `id - φ ∘ₗ ψ`. -/
theorem projection_ker_range_of_comp_eq_id (h : ψ ∘ₗ φ = id) :
    (ker ψ).projection (range φ) (isCompl_range_ker_of_leftInverse (LinearMap.congr_fun h)).symm =
      id - φ ∘ₗ ψ :=
  IsIdempotentElem.ext (Submodule.isIdempotentElem_projection _)
    (isIdempotentElem_id_sub_comp_of_comp_eq_id h)
    ⟨by rw [Submodule.range_projection, ker_eq_range_of_comp_eq_id h],
      by rw [Submodule.ker_projection, ← IsIdempotentElem.range_eq_ker
        (isIdempotentElem_comp_of_comp_eq_id h), range_comp_of_comp_eq_id h]⟩

variable {q : Rˣ}

/-- A composite acting by a unit splits the middle module as kernel and range. -/
theorem isCompl_ker_range_of_comp_eq_smul (h : ∀ y, ψ (φ y) = (q : R) • y) :
    IsCompl (ker ψ) (range φ) := by
  have he : ⇑(ψ ∘ₗ φ) = (q • · : N → N) := by
    funext y
    rw [comp_apply, h, Units.smul_def]
  have hb : Function.Bijective (ψ ∘ₗ φ) := by
    rw [he]
    exact MulAction.bijective q
  exact (bijective_comp_iff.mp hb).2.1.symm

/-- If the composite acts by a unit, subtracting the normalized image gives
the projection onto the kernel along the range. -/
theorem projection_ker_range_apply_of_comp_eq_smul (h : ∀ y, ψ (φ y) = (q : R) • y) (x : M) :
    (ker ψ).projection (range φ) (isCompl_ker_range_of_comp_eq_smul h) x =
      x - (↑q⁻¹ : R) • φ (ψ x) := by
  have hs := isCompl_ker_range_of_comp_eq_smul h
  obtain ⟨y, hy⟩ := Submodule.sub_projection_mem hs x
  have he : (q : R) • y = ψ x := by
    simpa only [h, map_sub, mem_ker.mp (Submodule.projection_apply_mem hs x), sub_zero]
      using congrArg ψ hy
  rw [← he, map_smul, smul_smul]
  simp [hy]

end Ring

section DivisionRing

variable {K M N : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] [FiniteDimensional K M]

/-- **Two retractions with sections are conjugate.** Let `M` be finite-dimensional over a
division ring, and let `ψ₁ ψ₂ : M →ₗ[K] N` have right inverses `φ₁ φ₂`, so `ψᵢ ∘ₗ φᵢ = id`.
Some automorphism `e` of `M` carries the first pair to the second: `ψ₂ ∘ₗ e = ψ₁` and
`e ∘ₗ φ₁ = φ₂`. It is `e = φ₂ ψ₁ + σ (id - φ₁ ψ₁)` for an isomorphism `σ` from `ker ψ₁` onto
`ker ψ₂`, which exists because both kernels have dimension `finrank M - finrank N`. -/
theorem exists_linearEquiv_comp_eq_of_comp_eq_id {φ₁ φ₂ : N →ₗ[K] M} {ψ₁ ψ₂ : M →ₗ[K] N}
    (h₁ : ψ₁ ∘ₗ φ₁ = id) (h₂ : ψ₂ ∘ₗ φ₂ = id) :
    ∃ e : M ≃ₗ[K] M, ψ₂ ∘ₗ e.toLinearMap = ψ₁ ∧ e.toLinearMap ∘ₗ φ₁ = φ₂ := by
  have hψφ₁ (c : N) : ψ₁ (φ₁ c) = c := LinearMap.congr_fun h₁ c
  have hψφ₂ (c : N) : ψ₂ (φ₂ c) = c := LinearMap.congr_fun h₂ c
  have hfin : Module.finrank K (ker ψ₁) = Module.finrank K (ker ψ₂) := by
    have hr₁ := ψ₁.finrank_range_add_finrank_ker
    have hr₂ := ψ₂.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr fun c ↦ ⟨_, hψφ₁ c⟩, finrank_top] at hr₁
    rw [range_eq_top.mpr fun c ↦ ⟨_, hψφ₂ c⟩, finrank_top] at hr₂
    omega
  let σ := LinearEquiv.ofFinrankEq _ _ hfin
  -- The projection `id - φ₁ ψ₁` onto `ker ψ₁`.
  let p : M →ₗ[K] ker ψ₁ := (id - φ₁ ∘ₗ ψ₁).codRestrict _ fun x ↦ by simp [hψφ₁]
  have hp (x : M) : (p x : M) = x - φ₁ (ψ₁ x) := by simp [p, codRestrict_apply]
  let f := φ₂ ∘ₗ ψ₁ + (ker ψ₂).subtype ∘ₗ σ.toLinearMap ∘ₗ p
  have hψf (x : M) : ψ₂ (f x) = ψ₁ x := by
    have := (σ (p x)).property
    rw [mem_ker] at this
    simp [f, hψφ₂, this]
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ by
    have hψx : ψ₁ x = 0 := by rw [← hψf, hx, map_zero]
    have hpx : p x = 0 := σ.injective <| Subtype.ext <| by simpa [f, hψx] using hx
    simpa [hp, hψx] using congrArg Subtype.val hpx
  refine ⟨LinearEquiv.ofInjectiveEndo f hinj, ext fun x ↦ by simp [hψf], ext fun c ↦ ?_⟩
  have : p (φ₁ c) = 0 := Subtype.ext <| by rw [hp, hψφ₁, sub_self, ZeroMemClass.coe_zero]
  simp [f, hψφ₁, this]

end DivisionRing

end LinearMap
