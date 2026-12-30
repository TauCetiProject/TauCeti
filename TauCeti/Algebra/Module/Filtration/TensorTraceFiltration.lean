/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Jump
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# The trace of a filtration of a scalar extension

Let `K` be an algebra over `L` and let `N` be an `L`-module. A filtration `Fil` of the scalar
extension `K ⊗ N` induces the filtration `TauCeti.tensorTraceFiltration L Fil` of `N`, whose member
at `i` consists of the `x` with `1 ⊗ x` in `Fil i`. It is the pullback of `Fil` along the semilinear
map `x ↦ 1 ⊗ x`, and is called the trace of `Fil` on `N`. The jump of `x` for the trace is the jump
of `1 ⊗ x`.

The Hodge filtration of a filtered isocrystal is defined only after a scalar extension; its trace
measures the vectors of the isocrystal itself, for instance along an orbit of the Frobenius.

## Main definitions

* `TauCeti.tensorTraceFiltration L Fil`: the filtration of `N` induced by a filtration of `K ⊗ N`.

## Main results

* `TauCeti.tensorTraceFiltration_antitone`: the trace of a decreasing filtration is decreasing.
* `TauCeti.iSup_tensorTraceFiltration_eq_top`: the trace of a decreasing exhaustive filtration is
  exhaustive.
* `TauCeti.iInf_tensorTraceFiltration_eq_bot`: if `x ↦ 1 ⊗ x` is injective, the trace of a separated
  filtration is separated.
* `TauCeti.hasFiltrationJump_tensorTraceFiltration_iff`,
  `TauCeti.filtrationJump_tensorTraceFiltration`: the jump of `x` for the trace is that of `1 ⊗ x`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (L : Type*) {K N : Type*} [CommSemiring L] [Semiring K] [Algebra L K] [AddCommMonoid N]
  [Module L N]

/-- The trace on `N` of a filtration of `K ⊗[L] N`: its member at `i` consists of the `x` with
`1 ⊗ x` in `Fil i`. -/
def tensorTraceFiltration (Fil : ℤ → Submodule K (K ⊗[L] N)) (i : ℤ) : Submodule L N :=
  (Fil i).comap (TensorProduct.mkSemilinear L K)

variable {L} {Fil : ℤ → Submodule K (K ⊗[L] N)} {i d : ℤ} {x : N}

variable (L Fil i) in
/-- The member at `i` of the trace of a filtration is the pullback of its member at `i` along the
semilinear map `x ↦ 1 ⊗ x`. -/
theorem tensorTraceFiltration_def :
    tensorTraceFiltration L Fil i = (Fil i).comap (TensorProduct.mkSemilinear L K) := (rfl)

/-- A vector `x` lies in the trace of a filtration of `K ⊗[L] N` when `1 ⊗ x` lies in the
filtration. -/
@[simp]
theorem mem_tensorTraceFiltration :
    x ∈ tensorTraceFiltration L Fil i ↔ (1 : K) ⊗ₜ[L] x ∈ Fil i := by
  simp [tensorTraceFiltration]

/-- The trace of a decreasing filtration is decreasing. -/
theorem tensorTraceFiltration_antitone (hFil : Antitone Fil) :
    Antitone (tensorTraceFiltration L Fil) :=
  fun _ _ hij ↦ Submodule.comap_mono (hFil hij)

/-- The trace of a decreasing exhaustive filtration is exhaustive. -/
theorem iSup_tensorTraceFiltration_eq_top (hFil : Antitone Fil) (htop : ⨆ i, Fil i = ⊤) :
    ⨆ i, tensorTraceFiltration L Fil i = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed Fil hFil.directed_le).1
    (htop ▸ Submodule.mem_top : (1 : K) ⊗ₜ[L] x ∈ ⨆ i, Fil i)
  exact le_iSup (tensorTraceFiltration L Fil) i (mem_tensorTraceFiltration.2 hi)

/-- If the map `x ↦ 1 ⊗ x` is injective, for instance if `K` is faithfully flat over `L`, then the
trace of a separated filtration is separated. -/
theorem iInf_tensorTraceFiltration_eq_bot (hinj : Function.Injective (TensorProduct.mk L K N 1))
    (hbot : ⨅ i, Fil i = ⊥) : ⨅ i, tensorTraceFiltration L Fil i = ⊥ := by
  simp only [tensorTraceFiltration_def]
  rw [← Submodule.comap_iInf, hbot, Submodule.comap_bot]
  exact LinearMap.ker_eq_bot_of_injective fun _ _ h ↦ hinj (by simpa using h)

/-- A vector `x` has the jump `d` for the trace of a filtration of `K ⊗[L] N` exactly when `1 ⊗ x`
has the jump `d`. -/
@[simp]
theorem hasFiltrationJump_tensorTraceFiltration_iff :
    HasFiltrationJump (tensorTraceFiltration L Fil) x d ↔
      HasFiltrationJump Fil ((1 : K) ⊗ₜ[L] x) d := by
  rw [← TensorProduct.mkSemilinear_apply]
  exact hasFiltrationJump_comap_iff (TensorProduct.mkSemilinear L K)

/-- The jump of `x` for the trace of a filtration of `K ⊗[L] N` is the jump of `1 ⊗ x`. -/
@[simp]
theorem filtrationJump_tensorTraceFiltration :
    filtrationJump (tensorTraceFiltration L Fil) x = filtrationJump Fil ((1 : K) ⊗ₜ[L] x) := by
  rw [← TensorProduct.mkSemilinear_apply]
  exact filtrationJump_comap (TensorProduct.mkSemilinear L K)

end TauCeti
