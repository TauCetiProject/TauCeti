/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Filtration.Unipotent

/-!
# Generalized eigenspaces of endomorphisms acting by scalars on graded pieces

Let `F : ℤ → Submodule R M` be an exhaustive decreasing filtration and `f` an endomorphism of `M`
acting on each graded piece `F i / F (i + 1)` by a scalar `c i`, that is,
`f x - c i • x ∈ F (i + 1)` for `x ∈ F i`. Suppose the scalar is `a` on the `k` bottom pieces
`F i / F (i + 1)`, `m ≤ i < m + k`, with `F (m + k) = 0`, and that `a - c i` is a unit for every
`i < m`. Then the generalized `a`-eigenspace of `f` is the step `F m`, and `(f - a) ^ k` already
kills it (`Module.End.maxGenEigenspace_eq_of_apply_sub_smul_mem`,
`Module.End.genEigenspace_eq_of_apply_sub_smul_mem`). The pieces `F i / F (i + 1)` with `i < m`
contribute nothing: on them `f - a` differs from `f - c i` by the unit `a - c i`, so `f - a`
cannot carry a vector outside `F m` into `F m` (`Module.End.mem_of_apply_sub_smul_mem`). In
particular every endomorphism commuting with `f` preserves `F m`
(`Module.End.mapsTo_of_commute_of_apply_sub_smul_mem`).

When `k = 2`, the block `F m` is an extension of the graded piece `F m / F (m + 1)` by
`F (m + 1)`, and `f - a` vanishes on both, so `(f - a) ^ 2 = 0` on `F m` and `f - a` factors
through a map `F m / F (m + 1) → F (m + 1)`, the nilpotent part of `f` on the block. This map is
`Submodule.Subquotient.lift (f - a • 1)`, for the general construction
`Submodule.Subquotient.lift g`: the map `p / q → r` induced by a linear map `g` sending `p` into
`r` and killing `p ⊓ q`. It is the unique map through which `g` factors
(`Submodule.Subquotient.eq_lift_iff`), it is natural for maps compatible with `g`
(`Submodule.Subquotient.restrict_comp_lift`), and it vanishes exactly when `g` kills `p`
(`Submodule.Subquotient.lift_eq_zero_iff`). For a finitely semisimple `f` the nilpotent part
vanishes on any block inside the generalized eigenspace
(`Module.End.IsFinitelySemisimple.subquotientLift_sub_smul_one_eq_zero`), while for the Jordan
block `[[a, 1], [0, a]]` with its flag it does not; the scalars on the graded pieces do not
determine it.

This is the linear algebra of the repeated Sen block of Boxer, Calegari, Gee and Pilloni. There
`f` is the Sen operator `Θ` on the ordinary part `V ⊗ ℂ_p` of completed cohomology of `GSp₄` at
the weight `λ = (1, 1; w)`, with its four-step filtration whose graded pieces `Gr³, Gr², Gr¹, Gr⁰`
(from the bottom) carry the Sen scalars `a, a, a - 1, a - 1` for `a = -1 - w/2`. The theorems
above, with `k = 2`, identify the generalized eigenspace `V_a` with the bottom extension
`0 → Gr³ → V_a → Gr² → 0`, prove `(Θ - a) ^ 2 = 0` on it, and give the induced map
`N_a : Gr² → Gr³`.

## References

* G. Boxer, F. Calegari, T. Gee and V. Pilloni, *Modularity theorems for abelian surfaces*,
  arXiv:2502.20645, §4.10.8.
-/

public section

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {f : End R M}
  {F : ℤ → Submodule R M}

/-- If `f` acts by the scalar `a` on the graded pieces `F i / F (i + 1)`, `m ≤ i < m + k`, then
`(f - a) ^ k` sends `F m` into `F (m + k)`. -/
theorem pow_sub_smul_one_apply_mem {a : R} {m : ℤ} {k : ℕ}
    (hc : ∀ i, m ≤ i → i < m + k → ∀ x ∈ F i, f x - a • x ∈ F (i + 1)) {x : M} (hx : x ∈ F m) :
    ((f - a • 1) ^ k) x ∈ F (m + k) := by
  induction k generalizing m x with
  | zero => simpa using hx
  | succ k ih =>
    have hy : (f - a • 1) x ∈ F (m + 1) := by
      simpa using hc m le_rfl (by omega) x hx
    have h := ih (m := m + 1) (fun i hi hik ↦ hc i (by omega) (by push_cast at hik ⊢; omega)) hy
    rw [pow_succ, mul_apply_eq_comp, show m + ((k + 1 : ℕ) : ℤ) = m + 1 + k by push_cast; ring]
    exact h

/-- If `f` acts by the scalar `a` on the graded pieces `F i / F (i + 1)`, `m ≤ i < m + k`, and
`F (m + k) = 0`, then `(f - a) ^ k` kills `F m`. -/
theorem le_genEigenspace_of_apply_sub_smul_mem {a : R} {m : ℤ} {k : ℕ} (hbot : F (m + k) = ⊥)
    (hc : ∀ i, m ≤ i → i < m + k → ∀ x ∈ F i, f x - a • x ∈ F (i + 1)) :
    F m ≤ f.genEigenspace a k := fun x hx ↦ by
  rw [mem_genEigenspace_nat, LinearMap.mem_ker, ← Submodule.mem_bot R, ← hbot]
  exact pow_sub_smul_one_apply_mem hc hx

/-- Let `F` be an exhaustive decreasing filtration on which `f` acts on each graded piece
`F i / F (i + 1)`, `i < m`, by a scalar `c i` with `a - c i` a unit. Then the generalized
`a`-eigenspace of `f` is contained in `F m`. -/
theorem maxGenEigenspace_le_of_apply_sub_smul_mem (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    {c : ℤ → R} {a : R} {m : ℤ} (hc : ∀ i < m, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hu : ∀ i < m, IsUnit (a - c i)) : f.maxGenEigenspace a ≤ F m := by
  intro x hx
  obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace a x).mp hx
  -- Peel off one factor of `f - a` at a time, starting from `(f - a) ^ k x = 0 ∈ F m`.
  suffices h : ∀ j : ℕ, ∀ y : M, ((f - a • 1) ^ j) y ∈ F m → y ∈ F m from
    h k x (hk ▸ zero_mem _)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro y hy
    rw [pow_succ, mul_apply_eq_comp] at hy
    exact mem_of_apply_sub_smul_mem hF hex hc hu (by simpa using ih _ hy)

/-- **The generalized eigenspace of an endomorphism acting by scalars on graded pieces.** Let `F`
be an exhaustive decreasing filtration with `F (m + k) = 0`, and let `f` act on each graded piece
`F i / F (i + 1)` by a scalar `c i`, equal to `a` for `m ≤ i < m + k`, with `a - c i` a unit for
`i < m`. Then the generalized `a`-eigenspace of `f` is `F m`. -/
theorem maxGenEigenspace_eq_of_apply_sub_smul_mem (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    {c : ℤ → R} {a : R} {m : ℤ} {k : ℕ} (hbot : F (m + k) = ⊥)
    (hc : ∀ i < m + k, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (ha : ∀ i, m ≤ i → i < m + k → c i = a) (hu : ∀ i < m, IsUnit (a - c i)) :
    f.maxGenEigenspace a = F m :=
  le_antisymm (maxGenEigenspace_le_of_apply_sub_smul_mem hF hex (fun i hi ↦ hc i (by omega)) hu)
    ((le_genEigenspace_of_apply_sub_smul_mem hbot fun i hi hik ↦ ha i hi hik ▸ hc i hik).trans
      (f.genEigenspace_le_maximal a k))

/-- Under the hypotheses of `Module.End.maxGenEigenspace_eq_of_apply_sub_smul_mem`, the kernel of
`(f - a) ^ k` is already `F m`, so `(f - a) ^ k` vanishes on the generalized `a`-eigenspace. -/
theorem genEigenspace_eq_of_apply_sub_smul_mem (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    {c : ℤ → R} {a : R} {m : ℤ} {k : ℕ} (hbot : F (m + k) = ⊥)
    (hc : ∀ i < m + k, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (ha : ∀ i, m ≤ i → i < m + k → c i = a) (hu : ∀ i < m, IsUnit (a - c i)) :
    f.genEigenspace a k = F m :=
  le_antisymm
    ((f.genEigenspace_le_maximal a k).trans
      (maxGenEigenspace_eq_of_apply_sub_smul_mem hF hex hbot hc ha hu).le)
    (le_genEigenspace_of_apply_sub_smul_mem hbot fun i hi hik ↦ ha i hi hik ▸ hc i hik)

/-- Under the hypotheses of `Module.End.maxGenEigenspace_eq_of_apply_sub_smul_mem`, every
endomorphism commuting with `f` preserves `F m`, whether or not it preserves the other steps. -/
theorem mapsTo_of_commute_of_apply_sub_smul_mem (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    {c : ℤ → R} {a : R} {m : ℤ} {k : ℕ} (hbot : F (m + k) = ⊥)
    (hc : ∀ i < m + k, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (ha : ∀ i, m ≤ i → i < m + k → c i = a) (hu : ∀ i < m, IsUnit (a - c i)) {g : End R M}
    (hfg : Commute f g) : Set.MapsTo g (F m) (F m) := by
  rw [← maxGenEigenspace_eq_of_apply_sub_smul_mem hF hex hbot hc ha hu]
  exact mapsTo_maxGenEigenspace_of_comm hfg a

/-- For a finitely semisimple `f`, the map `p / q → r` induced by `f - a` vanishes on every `p`
inside the generalized `a`-eigenspace: a semisimple endomorphism has no nilpotent part. -/
theorem IsFinitelySemisimple.subquotientLift_sub_smul_one_eq_zero (hf : f.IsFinitelySemisimple)
    {a : R} {p q r : Submodule R M} (hpa : p ≤ f.maxGenEigenspace a)
    (hp : p ≤ r.comap (f - a • 1)) (hq : p ⊓ q ≤ LinearMap.ker (f - a • 1)) :
    Submodule.Subquotient.lift (f - a • 1) hp hq = 0 := by
  rw [Submodule.Subquotient.lift_eq_zero_iff]
  intro x hx
  have h := hf.maxGenEigenspace_eq_eigenspace a ▸ hpa hx
  rw [mem_eigenspace_iff] at h
  simp [h]

end Module.End
