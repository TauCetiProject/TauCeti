/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Filtration.Jump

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

open TauCeti

namespace Submodule.Subquotient

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {p q : Submodule R M} {r : Submodule R N}

/-- The map `p / q → r`, `[x] ↦ g x`, induced by a linear map `g` that sends `p` into `r` and
kills the elements of `p` lying in `q`. -/
def lift (g : M →ₗ[R] N) (hp : p ≤ r.comap g) (hq : p ⊓ q ≤ LinearMap.ker g) :
    p.Subquotient q →ₗ[R] r :=
  (comap p.subtype q).liftQ (g.restrict fun _ hx ↦ hp hx) fun x hx ↦ by
    rw [LinearMap.mem_ker, ← Subtype.coe_inj, LinearMap.coe_restrict_apply, ZeroMemClass.coe_zero]
    exact LinearMap.mem_ker.mp (hq ⟨x.property, hx⟩)

variable {g : M →ₗ[R] N} {hp : p ≤ r.comap g} {hq : p ⊓ q ≤ LinearMap.ker g}

/-- The induced map sends the class of `x` to `g x`. -/
@[simp]
theorem lift_mk (x : p) : lift g hp hq (Quotient.mk x) = ⟨g x, hp x.property⟩ :=
  (rfl)

/-- The map induced by `g` is the only map `p / q → r` through which `g` factors. -/
theorem eq_lift_iff (φ : p.Subquotient q →ₗ[R] r) :
    φ = lift g hp hq ↔ ∀ x : p, (φ (Quotient.mk x) : N) = g x := by
  refine ⟨fun h x ↦ by simp [h], fun h ↦ ?_⟩
  refine linearMap_qext _ (LinearMap.ext fun x ↦ Subtype.ext ?_)
  simp [h]

/-- The map induced by `g` vanishes exactly when `g` kills `p`. -/
theorem lift_eq_zero_iff : lift g hp hq = 0 ↔ p ≤ LinearMap.ker g := by
  rw [eq_comm, eq_lift_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · simpa using (h ⟨x, hx⟩).symm
  · simpa using (LinearMap.mem_ker.mp (h x.property)).symm

/-- **Naturality of the induced map.** Let `φ : M → M'` and `ψ : N → N'` intertwine `g` and `g'`
and preserve the submodules. Then `ψ` carries the map induced by `g` to the map induced by `g'`,
composed with the map of subquotients induced by `φ`. -/
theorem restrict_comp_lift {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N']
    [Module R N'] {p' q' : Submodule R M'} {r' : Submodule R N'} {g' : M' →ₗ[R] N'}
    (hp' : p' ≤ r'.comap g') (hq' : p' ⊓ q' ≤ LinearMap.ker g') {φ : M →ₗ[R] M'}
    {ψ : N →ₗ[R] N'} (hcomm : ψ ∘ₗ g = g' ∘ₗ φ) (hφp : p ≤ p'.comap φ) (hφq : q ≤ q'.comap φ)
    (hψ : r ≤ r'.comap ψ) :
    (ψ.restrict fun _ hx ↦ hψ hx) ∘ₗ lift g hp hq = lift g' hp' hq' ∘ₗ map φ hφp hφq := by
  refine linearMap_qext _ (LinearMap.ext fun x ↦ Subtype.ext ?_)
  simpa using congr($hcomm x)

end Submodule.Subquotient

namespace Module.End

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {f : End R M}
  {F : ℤ → Submodule R M}

/-- Let `F` be an exhaustive decreasing filtration on which `f` acts on each graded piece
`F i / F (i + 1)`, `i < m`, by a scalar `c i` with `a - c i` a unit. If `f x - a • x` lies in
`F m`, then so does `x`. -/
theorem mem_of_apply_sub_smul_mem (hF : Antitone F) (hex : ⨆ i, F i = ⊤) {c : ℤ → R} {a : R}
    {m : ℤ} (hc : ∀ i < m, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hu : ∀ i < m, IsUnit (a - c i)) {x : M} (hx : f x - a • x ∈ F m) : x ∈ F m := by
  obtain ⟨b, hb⟩ : ∃ b, x ∈ F b := by
    rw [← Submodule.mem_iSup_of_directed F hF.directed_le, hex]
    exact Submodule.mem_top
  by_contra hxm
  obtain ⟨d, -, hdm, hd⟩ := exists_hasFiltrationJump_of_mem_of_notMem hF hb hxm
  -- At the last step `d < m` containing `x`, both `f x - c d • x` and `f x - a • x` lie in the next
  -- step, hence so does their difference `(a - c d) • x`.
  have hsub : (a - c d) • x ∈ F (d + 1) := by
    have h := Submodule.sub_mem _ (hc d hdm x hd.mem) (hF (Int.add_one_le_of_lt hdm) hx)
    rwa [sub_sub_sub_cancel_left, ← sub_smul] at h
  exact hd.notMem_add_one ((Submodule.smul_mem_iff_of_isUnit _ (hu d hdm)).mp hsub)

end Ring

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
