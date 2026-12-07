/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SelmerData.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.ZMod

/-!
# Dual local conditions on Selmer data

Given Selmer data `D`, localisation maps on supplied dual global and local modules, and
local bilinear pairings, `D.dual` imposes the orthogonal complements of the conditions of `D`.
The pairings may take values in any coefficient module, allowing both ring-valued finite
pairings and pairings into a divisible torsion module. No global duality theorem is assumed
or asserted by this construction.

Duality exchanges strict and relaxed conditions when the pairings separate the dual local
modules. Double duality holds whenever each local condition equals its double orthogonal;
triple duality holds without assumptions on the pairings. For perfect pairings of finite
`ℤ/n`-modules, dualising again with the flipped pairings and the original localisation maps
recovers `D`. Neither primality of `n` nor
freeness of the local modules is required. These are the algebraic operations needed to
equip paired cohomology diagrams with dual Selmer conditions.

## References

* B. Mazur and K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. 168 (2004),
  Definition 2.3.1 and Example 2.3.2.
-/

public section

namespace TauCeti.SelmerData

section General

variable {R : Type*} [CommSemiring R] {ι : Type*}
  {H : Type*} [AddCommMonoid H] [Module R H]
  {Hloc : ι → Type*} [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]
  {H' : Type*} [AddCommMonoid H'] [Module R H']
  {Hloc' : ι → Type*} [∀ v, AddCommMonoid (Hloc' v)] [∀ v, Module R (Hloc' v)]
  {P : Type*} [AddCommMonoid P] [Module R P]
  (D : SelmerData R ι H Hloc)
  (res : ∀ v, H' →ₗ[R] Hloc' v)
  (B : ∀ v, Hloc v →ₗ[R] Hloc' v →ₗ[R] P)

/-- Selmer data on a supplied dual localisation diagram, with conditions the right
orthogonal complements under the local pairings `B`. The dual global module and its
localisations are inputs, not the linear dual of the global cohomology module. -/
def dual : SelmerData R ι H' Hloc' where
  localization := res
  localCondition v := (D.localCondition v).orthogonalBilin (B v)

/-- The dual datum has the supplied localisation maps. -/
@[simp]
theorem dual_localization : (D.dual res B).localization = res :=
  (rfl)

/-- The dual local condition is the right orthogonal complement of the original one. -/
@[simp]
theorem dual_localCondition (v : ι) :
    (D.dual res B).localCondition v = (D.localCondition v).orthogonalBilin (B v) :=
  (rfl)

/-- A dual Selmer class pairs trivially with every original local condition. -/
theorem mem_selmerModule_dual_iff {c : H'} :
    c ∈ (D.dual res B).selmerModule ↔
      ∀ v, ∀ x ∈ D.localCondition v, B v x (res v c) = 0 := by
  simp only [mem_selmerModule_iff, dual_localization, dual_localCondition,
    Submodule.mem_orthogonalBilin]

/-- Replacing the original conditions replaces the dual conditions by their orthogonals. -/
@[simp]
theorem dual_withLocalConditions (L : ∀ v, Submodule R (Hloc v)) :
    (D.withLocalConditions L).dual res B =
      (D.dual res B).withLocalConditions (fun v => (L v).orthogonalBilin (B v)) := by
  apply SelmerData.ext (by simp)
  funext v
  simp

/-- Enlarging the original local conditions shrinks the dual Selmer module. -/
theorem selmerModule_dual_antitone :
    Antitone fun L : ∀ v, Submodule R (Hloc v) =>
      ((D.withLocalConditions L).dual res B).selmerModule := by
  intro L L' h
  simpa only [dual_withLocalConditions] using
    (D.dual res B).selmerModule_withLocalConditions_mono
    (fun v => Submodule.orthogonalBilin_le (h v))

/-- Duality takes a strict condition to a relaxed condition, without a nondegeneracy
assumption on the pairings. -/
@[simp]
theorem dual_strict (A : Set ι) :
    (D.strict A).dual res B = (D.dual res B).relax A := by
  apply SelmerData.ext (by simp)
  funext v
  by_cases hv : v ∈ A <;> simp [hv]

/-- Duality takes a relaxed condition to a strict condition when the local pairings
separate the dual local modules at the relaxed places. -/
@[simp]
theorem dual_relax (A : Set ι) (hB : ∀ v ∈ A, (B v).SeparatingRight) :
    (D.relax A).dual res B = (D.dual res B).strict A := by
  apply SelmerData.ext (by simp)
  funext v
  by_cases hv : v ∈ A
  · simp [hv, Submodule.orthogonalBilin_top_eq_ker,
      LinearMap.separatingRight_iff_flip_ker_eq_bot.mp (hB v hv)]
  · simp [hv]

/-- Strict and relaxed modifications at disjoint sets of places exchange roles under
duality. Disjointness is necessary because the last modification takes precedence. -/
theorem dual_strict_relax {A C : Set ι} (hAC : Disjoint A C)
    (hB : ∀ v ∈ C, (B v).SeparatingRight) :
    ((D.strict A).relax C).dual res B = ((D.dual res B).strict C).relax A := by
  rw [dual_relax _ _ _ C hB, dual_strict]
  apply SelmerData.ext (by simp)
  funext v
  by_cases ha : v ∈ A
  · have hc : v ∉ C := Set.disjoint_left.mp hAC ha
    simp [ha, hc]
  · by_cases hc : v ∈ C <;> simp [ha, hc]

/-- Double duality recovers the original datum when each local condition equals its double
orthogonal under the supplied pairings. -/
theorem dual_dual
    (h : ∀ v, ((D.localCondition v).orthogonalBilin (B v)).orthogonalBilin (B v).flip =
      D.localCondition v) :
    (D.dual res B).dual D.localization (fun v => (B v).flip) = D := by
  apply SelmerData.ext (by simp)
  funext v
  simpa only [dual_localCondition] using h v

/-- Dualising three times gives the first dual datum, without nondegeneracy assumptions. -/
@[simp]
theorem dual_dual_dual :
    ((D.dual res B).dual D.localization (fun v => (B v).flip)).dual res B =
      D.dual res B := by
  apply SelmerData.ext (by simp)
  funext v
  simp

end General

section Finite

variable {n : ℕ} [NeZero n] {ι : Type*}
  {H : Type*} [AddCommGroup H] [Module (ZMod n) H]
  {Hloc : ι → Type*} [∀ v, AddCommGroup (Hloc v)] [∀ v, Module (ZMod n) (Hloc v)]
  [∀ v, Finite (Hloc v)]
  {H' : Type*} [AddCommGroup H'] [Module (ZMod n) H']
  {Hloc' : ι → Type*} [∀ v, AddCommGroup (Hloc' v)] [∀ v, Module (ZMod n) (Hloc' v)]
  (D : SelmerData (ZMod n) ι H Hloc)
  (res : ∀ v, H' →ₗ[ZMod n] Hloc' v)
  (B : ∀ v, Hloc v →ₗ[ZMod n] Hloc' v →ₗ[ZMod n] ZMod n)
  [∀ v, (B v).IsPerfPair]

/-- Double duality of Selmer data with finite local modules over `ℤ/n`: use the flipped
local pairings and the original global and localisation diagram on the second step. -/
@[simp]
theorem dual_dual_zmod :
    (D.dual res B).dual D.localization (fun v => (B v).flip) = D :=
  D.dual_dual res B fun v =>
    Submodule.orthogonalBilin_flip_orthogonalBilin_zmod (D.localCondition v) (B v)

end Finite

end TauCeti.SelmerData
