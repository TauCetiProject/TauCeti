/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.LocalRing.Defs

import TauCeti.Algebra.MonoidAlgebra.LocalRing

/-!
# Group-algebra modules with a semilinear structure over a ring with a trace-one element

Let a finite group `G` act on a ring `B`, and suppose that some `c ∈ B` has trace
`∑ g, g • c = 1`. This holds for the coordinate ring `B` of a finite étale `G`-torsor, by the
Chase–Harrison–Rosenberg criterion, even when the order of `G` is not invertible. Let `V` be a
module over the group algebra `k[G]` which is also a `B`-module on which `G` acts semilinearly:
`g • (b • v) = (g • b) • (g • v)`. Geometrically, `V` is a quasi-coherent sheaf on a `G`-torsor
with its descent datum.

Such a `V` is a direct summand, as a `k[G]`-module, of the induced module `k[G] ⊗[k] V` of its
underlying `k`-module. The action map `a ⊗ v ↦ a • v` has the `k[G]`-linear section

  `v ↦ ∑ g, g ⊗ c • (g⁻¹ • v)`,

since `∑ g, g • (c • g⁻¹ • v) = (∑ g, g • c) • v = v`. Induced modules inherit projectivity and
flatness from the coefficients, so `V` is projective, respectively flat, over `k[G]` as soon as it
is projective, respectively flat, over `k`. When `G` is a commutative `p`-group and `k` is an
Artinian local ring in which `p` is not a unit, flat `k[G]`-modules are free, so `V` is then free
over `k[G]`, of arbitrary rank. Neither `V` nor `B` need be finite over `k`.

For `B` a finite étale `G`-torsor over a `k`-algebra `A` and `V = B`, or more generally the base
change to `B` of an `A`-module, this says that the coordinate ring of an étale Galois cover is
locally projective over the group algebra, and gives the freeness over `(O ⧸ ϖⁿ)[G]` of the
reductions of the Čech modules of an étale Galois cover with group a commutative `p`-group, where
`O` is a discrete valuation ring of residue characteristic `p`. In characteristic `p` no averaging
by `1 / #G` is available, and the element `c` replaces it.

## Main results

* `TauCeti.MonoidAlgebra.projective_of_sum_smul_eq_one`: `V` is projective over `k[G]` if it is
  projective over `k`.
* `TauCeti.MonoidAlgebra.flat_of_sum_smul_eq_one`: for commutative `G`, `V` is flat over `k[G]` if
  it is flat over `k`.
* `TauCeti.MonoidAlgebra.free_of_sum_smul_eq_one_of_isPGroup`: for a commutative `p`-group `G` and
  an Artinian local ring `k` in which `p` is not a unit, `V` is free over `k[G]` if it is flat over
  `k`.

## References

* S. U. Chase, D. K. Harrison, A. Rosenberg, *Galois theory and Galois cohomology of commutative
  rings*, Mem. Amer. Math. Soc. 52 (1965), Theorem 1.3 and Lemma 4.1.
* C. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018), Lemma 7.7.
-/

public section

open TensorProduct

namespace TauCeti.MonoidAlgebra

open _root_.MonoidAlgebra

section Split

variable {k B G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  [Module (MonoidAlgebra k G) V] [IsScalarTower k (MonoidAlgebra k G) V]

variable (k G V) in
/-- The action map `k[G] ⊗[k] V → V`, `a ⊗ v ↦ a • v`, from the induced module of the underlying
`k`-module of `V`. -/
private noncomputable def inducedSMul : MonoidAlgebra k G ⊗[k] V →ₗ[MonoidAlgebra k G] V :=
  equivariantOfLinearOfComm (TensorProduct.lift (Algebra.lsmul k k V).toLinearMap) fun g x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a v => simp [smul_tmul']
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

private theorem inducedSMul_tmul (a : MonoidAlgebra k G) (v : V) :
    inducedSMul k G V (a ⊗ₜ v) = a • v := by
  simp [inducedSMul]

variable [Semiring B] [Fintype G] [MulAction G B] [Module B V] [SMulCommClass k B V]

variable (k G V) in
/-- The `k[G]`-linear map `v ↦ ∑ g, g ⊗ c • (g⁻¹ • v)` into the induced module. It is a section
of `inducedSMul` when `c` has trace `1` and `G` acts semilinearly. -/
private noncomputable def inducedSection (c : B) :
    V →ₗ[MonoidAlgebra k G] MonoidAlgebra k G ⊗[k] V :=
  have := SMulCommClass.symm k B V
  equivariantOfLinearOfComm
    (∑ g : G, (TensorProduct.mk k (MonoidAlgebra k G) V (single g 1)) ∘ₗ
      (DistribSMul.toLinearMap k V c) ∘ₗ (GroupSMul.linearMap k V g⁻¹)) fun h v ↦ by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
      DistribSMul.toLinearMap_apply, GroupSMul.linearMap_apply, Finset.smul_sum, smul_tmul',
      smul_eq_mul, single_mul_single, mul_one, smul_smul]
    exact (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ by simp [mul_assoc]).symm

private theorem inducedSMul_comp_inducedSection {c : B} (hc : ∑ g : G, g • c = 1)
    (hV : ∀ (g : G) (b : B) (v : V), single g (1 : k) • b • v = (g • b) • single g (1 : k) • v) :
    inducedSMul k G V ∘ₗ inducedSection k G V c = .id := by
  ext v
  have h (g : G) : single g (1 : k) • c • single g⁻¹ (1 : k) • v = (g • c) • v := by
    rw [hV, smul_smul, single_mul_single, mul_inv_cancel, mul_one, ← one_def, one_smul]
  simp [inducedSection, inducedSMul_tmul, h, ← Finset.sum_smul, hc]

/-- **Semilinear modules over a ring with a trace-one element are projective over the group
algebra.** Let a finite group `G` act on `B`, with an element of trace `∑ g, g • c = 1`, and let `V`
be a `k[G]`-module with a `B`-module structure on which `G` acts semilinearly. If `V` is projective
over `k`, then it is projective over `k[G]`: it is a direct summand of the induced module
`k[G] ⊗[k] V`. -/
theorem projective_of_sum_smul_eq_one [Module.Projective k V] (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (hV : ∀ (g : G) (b : B) (v : V), single g (1 : k) • b • v = (g • b) • single g (1 : k) • v) :
    Module.Projective (MonoidAlgebra k G) V :=
  have ⟨_, hc⟩ := hc
  .of_split _ _ (inducedSMul_comp_inducedSection hc hV)

end Split

section Flat

variable {k B G V : Type*} [CommSemiring k] [Semiring B] [CommGroup G] [Fintype G] [MulAction G B]
  [AddCommMonoid V] [Module k V] [Module (MonoidAlgebra k G) V]
  [IsScalarTower k (MonoidAlgebra k G) V] [Module B V] [SMulCommClass k B V]

/-- **Semilinear modules over a ring with a trace-one element are flat over the group algebra.**
For a finite commutative group `G` acting on `B` with an element of trace `∑ g, g • c = 1`, a
`k[G]`-module `V` with a `B`-module structure on which `G` acts semilinearly is flat over `k[G]` as
soon as it is flat over `k`. -/
theorem flat_of_sum_smul_eq_one [Module.Flat k V] (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (hV : ∀ (g : G) (b : B) (v : V), single g (1 : k) • b • v = (g • b) • single g (1 : k) • v) :
    Module.Flat (MonoidAlgebra k G) V :=
  have ⟨_, hc⟩ := hc
  .of_retract _ _ (inducedSMul_comp_inducedSection hc hV)

end Flat

section Free

variable {k B G V : Type*} [CommRing k] [Semiring B] [CommGroup G] [Fintype G] [MulAction G B]
  [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k G) V]
  [IsScalarTower k (MonoidAlgebra k G) V] [Module B V] [SMulCommClass k B V]

/-- **Semilinear modules over a ring with a trace-one element are free over the group algebra of
a `p`-group.** Let `G` be a finite commutative `p`-group acting on `B` with an element of trace
`∑ g, g • c = 1`, and let `k` be an Artinian local ring in which `p` is not a unit, such as
`O ⧸ ϖⁿ` for a discrete valuation ring `O` of residue characteristic `p` and `n ≥ 1`. A
`k[G]`-module `V` with a `B`-module structure on which `G` acts semilinearly is free over `k[G]`,
of arbitrary rank, as soon as it is flat over `k`. -/
theorem free_of_sum_smul_eq_one_of_isPGroup [IsLocalRing k] [IsArtinianRing k] {p : ℕ}
    [Fact p.Prime] (hp : ¬IsUnit (p : k)) (hG : IsPGroup p G) [Module.Flat k V]
    (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (hV : ∀ (g : G) (b : B) (v : V), single g (1 : k) • b • v = (g • b) • single g (1 : k) • v) :
    Module.Free (MonoidAlgebra k G) V :=
  have := flat_of_sum_smul_eq_one hc hV
  free_of_flat_of_isPGroup hp hG

end Free

end TauCeti.MonoidAlgebra
