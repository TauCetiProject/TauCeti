/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Semilinear maps on a product along one coordinate

A nonzero semilinear map `f : (ι → R) →ₛₗ[σ] M` on a finite product is nonzero at some coordinate
vector. Setting one coordinate of its argument to `t` adds `σ t` times its value at that coordinate
vector to its value with the coordinate zeroed. Hence, over a semiring with left-cancellative
addition, replacing the coordinate `i` of `v` by the value `f v` of a semilinear functional
`f : (ι → R) →ₛₗ[τ] R` is injective if `t ↦ τ t * f (Pi.single i 1)` is injective, for a linear
functional if its coefficient `f (Pi.single i 1)` is right-regular. Forgetting the first
coordinate of `Fin (n + 1) → R` has kernel the first coordinate axis. A tuple lies in the kernel of
the restriction `v ↦ v ∘ f` exactly when it vanishes on the image of `f`, and over a division ring
the tuples vanishing on the image of an injective map `f : κ → ι` of finite types form a subspace of
codimension `card κ`. For finite-dimensional `V`, the vectors at which the coordinates in a finite
set `I` of a linear map `V →ₗ[K] J → K` vanish contain a subspace of codimension at most `#I`.

## Main results

* `LinearMap.exists_apply_single_ne_zero`: a nonzero semilinear map on a finite product `ι → R`
  is nonzero at some coordinate vector.
* `LinearMap.apply_update_eq_add_smul`: for a semilinear map `f : (ι → R) →ₛₗ[σ] M`, setting the
  coordinate `i` of `x` to `t` adds `σ t` times the value at `Pi.single i 1` to the value at `x`
  with that coordinate zeroed.
* `LinearMap.update_with_apply_injective`: over a semiring with left-cancellative addition,
  replacing one coordinate `i` of `v` by the value of a semilinear functional
  `f : (ι → R) →ₛₗ[τ] R` is injective if `t ↦ τ t * f (Pi.single i 1)` is injective; for a linear
  functional, if the coefficient `f (Pi.single i 1)` is right-regular.
* `LinearMap.ker_funLeft_succ`: forgetting the first coordinate of `Fin (n + 1) → R` has kernel the
  first coordinate axis `R ∙ Pi.single 0 1`.
* `LinearMap.mem_ker_funLeft`: a tuple lies in the kernel of `v ↦ v ∘ f` exactly when it vanishes
  on the image of `f`.
* `LinearMap.finrank_ker_funLeft_of_injective`: over a division ring, the kernel of the restriction
  `v ↦ v ∘ f` along an injective map `f : κ → ι` of finite types has dimension `card ι - card κ`.
* `LinearMap.exists_submodule_finrank_le_card_add_finrank`: the coordinates in `I` of a linear map
  vanish on a subspace `W` with `finrank K V ≤ #I + finrank K W`.

These coordinate arguments are adapted from [KLS](https://github.com/human-ai-mathematics/kls-lean),
commit `65810c73f9dd7945fc646ab484cb19d673f5291d`,
`formalization/FunctionalInequalities/Analysis/`, files `PiCoordinates.lean` and
`Sard/CoordinateChange.lean`.
-/

public section

namespace LinearMap

variable {ι R S M : Type*} [DecidableEq ι] [Semiring R] [Semiring S] [AddCommMonoid M] [Module S M]
  {σ : R →+* S}

/-- A nonzero semilinear map on a finite product `ι → R` is nonzero on some coordinate vector. -/
theorem exists_apply_single_ne_zero [Finite ι] (f : (ι → R) →ₛₗ[σ] M) (hf : f ≠ 0) :
    ∃ i : ι, f (Pi.single i 1) ≠ 0 := by
  by_contra! h
  exact hf <| (Pi.basisFun R ι).ext fun i ↦ by simpa using h i

/-- The value of a semilinear map `f : (ι → R) →ₛₗ[σ] M` after setting the coordinate `i` of `x`
to `t` is its value with that coordinate set to zero, plus `σ t` times its value at the coordinate
vector `Pi.single i 1`. -/
theorem apply_update_eq_add_smul (f : (ι → R) →ₛₗ[σ] M) (x : ι → R) (i : ι) (t : R) :
    f (Function.update x i t) = f (Function.update x i 0) + σ t • f (Pi.single i 1) := by
  -- `Function.update_add` splits the update as `update x i 0 + update 0 i t`, and
  -- `update 0 i t` is `Pi.single i t = t • Pi.single i 1` by the definition of `Pi.single`.
  have hsplit : Function.update x i t = Function.update x i 0 + t • Pi.single i 1 := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one, Pi.single]
    simpa using Function.update_add x 0 i 0 t
  simp [hsplit]

/-- Over a semiring with left-cancellative addition, replacing the coordinate `i` of `v` by the
value `f v` of a semilinear functional `f : (ι → R) →ₛₗ[τ] R` is injective when `t ↦ τ t * c` is
injective, where `c = f (Pi.single i 1)`. For a linear functional this says that `c` is
right-regular. -/
theorem update_with_apply_injective [IsLeftCancelAdd R] {τ : R →+* R} (f : (ι → R) →ₛₗ[τ] R)
    (i : ι) (hf : Function.Injective fun t ↦ τ t * f (Pi.single i 1)) :
    Function.Injective fun v ↦ Function.update v i (f v) := by
  intro v w h
  have hrest : Function.update v i 0 = Function.update w i 0 := by
    simpa only [Function.update_idem] using congrArg (fun x : ι → R ↦ Function.update x i 0) h
  -- Split off the coordinate `i` on both sides of `f v = f w` and cancel the common summand.
  have hsplit (x : ι → R) : f x = f (Function.update x i 0) + τ (x i) * f (Pi.single i 1) := by
    simpa only [Function.update_eq_self, smul_eq_mul] using apply_update_eq_add_smul f x i (x i)
  have hfvw : f v = f w := by simpa using congrFun h i
  rw [hsplit v, hsplit w, hrest] at hfvw
  have hvw : v i = w i := hf (add_left_cancel hfvw)
  calc v = Function.update (Function.update v i 0) i (v i) := by simp
    _ = w := by simp [hrest, hvw]

/-- **Forgetting the first coordinate has kernel the first coordinate axis.** The restriction
`v ↦ v ∘ Fin.succ` of `Fin (n + 1) → R` to the last `n` coordinates has kernel
`R ∙ Pi.single 0 1`. -/
theorem ker_funLeft_succ {n : ℕ} :
    ker (funLeft R R (Fin.succ : Fin n → Fin (n + 1))) = R ∙ (Pi.single 0 1 : Fin (n + 1) → R) := by
  ext x
  rw [mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x 0, funext fun i ↦ ?_⟩, ?_⟩
  · cases i using Fin.cases with
    | zero => simp
    | succ j => simpa [Fin.succ_ne_zero] using (congrFun hx j).symm
  · rintro ⟨a, rfl⟩
    funext j
    simp [funLeft_apply, Fin.succ_ne_zero]

omit [DecidableEq ι] in
/-- A tuple lies in the kernel of the restriction `v ↦ v ∘ f` exactly when it vanishes on the image
of `f`. -/
theorem mem_ker_funLeft {κ : Type*} {f : κ → ι} {v : ι → M} :
    v ∈ ker (funLeft S M f) ↔ ∀ a, v (f a) = 0 := by
  simp [funext_iff, funLeft_apply]

omit [DecidableEq ι] in
/-- **Tuples vanishing on the image of an injective map.** Over a division ring, for an injective
map `f : κ → ι` of finite types, the tuples `v : ι → K` with `v ∘ f = 0` form a subspace of
dimension `card ι - card κ`. -/
theorem finrank_ker_funLeft_of_injective {K κ : Type*} [DivisionRing K] [Fintype ι] [Fintype κ]
    {f : κ → ι} (hf : Function.Injective f) :
    Module.finrank K (ker (funLeft K K f)) = Fintype.card ι - Fintype.card κ := by
  simpa only [Module.finrank_fintype_fun_eq_card] using
    finrank_ker_eq_sub_of_surjective (funLeft K K f) (funLeft_surjective_of_injective K K f hf)

omit [DecidableEq ι] in
/-- The coordinates in `I` of `L` vanish on a subspace `W` with `finrank K V ≤ #I + finrank K W`.
For finite-dimensional `V` this bounds the codimension by `#I`. -/
theorem exists_submodule_finrank_le_card_add_finrank {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (L : V →ₗ[K] ι → K) (I : Finset ι) :
    ∃ W : Submodule K V, Module.finrank K V ≤ I.card + Module.finrank K W ∧
      ∀ v ∈ W, ∀ i ∈ I, L v i = 0 := by
  let L' := funLeft K K (Subtype.val : I → ι) ∘ₗ L
  refine ⟨ker L', ?_, fun v hv i hi ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos (Module.finrank K V) with hV | hV
    · exact hV.le.trans (Nat.zero_le _)
    have : Module.Finite K V := Module.finite_of_finrank_pos hV
    rw [← finrank_range_add_finrank_ker L']
    gcongr
    simpa using Submodule.finrank_le (range L')
  · simpa only [L', comp_apply, funLeft_apply, Pi.zero_apply] using
      congrFun (mem_ker.1 hv) ⟨i, hi⟩

end LinearMap
