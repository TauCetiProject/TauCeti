/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.LocalRing.Defs

import TauCeti.Algebra.MonoidAlgebra.LocalRing
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RepresentationTheory.GroupAlgebra.TraceSplit

/-!
# Group-algebra modules with a semilinear structure over a ring with a trace-one element

Let a finite group `G` act on a ring `B`, and suppose that some `c ∈ B` has trace
`∑ g, g • c = 1`. This holds for the coordinate ring `B` of a finite étale `G`-torsor, by the
Chase–Harrison–Rosenberg criterion, even when the order of `G` is not invertible. Let `V` be a
module over the group algebra `k[G]` which is also a `B`-module on which `G` acts semilinearly:
`g • (b • v) = (g • b) • (g • v)`. Geometrically, `V` is a quasi-coherent sheaf on a `G`-torsor
with its descent datum.

Multiplication by `c` is then a `k`-linear endomorphism of `V` whose sum of conjugates
`∑_g g⁻¹ c (g ·)` is the identity, since `g⁻¹ • (c • g • v) = (g⁻¹ • c) • v`. By Higman's criterion
for the trivial subgroup (`TauCeti.moduleProjective_of_sumOfConjugates_eq_id`), `V` is projective
over `k[G]` as soon as it is projective over `k`. Averaging the `k`-linear section `v ↦ 1 ⊗ v` of
the action map `TauCeti.tensorSMul` from the induced module `k[G] ⊗[k] V` in the same way
(`TauCeti.exists_rightInverse_of_sumOfConjugates_eq_id`) makes `V` a retract of `k[G] ⊗[k] V`, so
`V` is flat over `k[G]` as soon as it is flat over `k`. When `G` is a commutative `p`-group and `k`
is an Artinian local ring in which `p` is not a unit, flat `k[G]`-modules are free, so `V` is then
free over `k[G]`, of arbitrary rank. Neither `V` nor `B` need be finite over `k`.

For `B` a finite étale `G`-torsor over a `k`-algebra `A` and `V = B`, or more generally the base
change to `B` of an `A`-module, this says that the coordinate ring of an étale Galois cover is
locally projective over the group algebra. For `G` a commutative `p`-group and `k = O ⧸ ϖⁿ`, where
`O` is a discrete valuation ring of residue characteristic `p`, it applies to the reductions modulo
`ϖⁿ` of the Čech modules of an étale Galois cover once these reductions are identified with base
changes of a torsor over `A ⧸ ϖⁿ`. In characteristic `p` no averaging by `1 / #G` is available,
and the element `c` replaces it.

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
* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018), Lemma 7.7.
-/

public section

namespace TauCeti.MonoidAlgebra

open _root_.MonoidAlgebra

section Split

variable {k B G V : Type*} [CommRing k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  [Module (MonoidAlgebra k G) V] [IsScalarTower k (MonoidAlgebra k G) V] [Semiring B]
  [MulAction G B] [Module B V] [SMulCommClass k B V]

/-- If `c` has trace `1` and `G` acts semilinearly, then the sum of conjugates
`∑_g g⁻¹ c (g ·)` of multiplication by `c` is the identity of `V`. -/
private theorem exists_sumOfConjugates_eq_id {c : B} (hc : ∑ g : G, g • c = 1)
    (hV : ∀ (g : G) (b : B) (v : V), single g (1 : k) • b • v = (g • b) • single g (1 : k) • v) :
    ∃ φ : V →ₗ[k] V, φ.sumOfConjugates G = LinearMap.id := by
  have := SMulCommClass.symm k B V
  refine ⟨DistribSMul.toLinearMap k V c, LinearMap.ext fun v ↦ ?_⟩
  have h (g : G) : single g⁻¹ (1 : k) • c • single g (1 : k) • v = (g⁻¹ • c) • v := by
    rw [hV, smul_smul, single_mul_single, inv_mul_cancel, mul_one, ← one_def, one_smul]
  simp only [LinearMap.sumOfConjugates_apply, LinearMap.conjugate_apply,
    DistribSMul.toLinearMap_apply, h, LinearMap.id_apply, ← Finset.sum_smul]
  rw [Fintype.sum_equiv (Equiv.inv G) (fun g ↦ g⁻¹ • c) (· • c) fun _ ↦ rfl, hc, one_smul]

/-- **Semilinear modules over a ring with a trace-one element are projective over the group
algebra.** Let a finite group `G` act on `B`, with an element of trace `∑ g, g • c = 1`, and let `V`
be a `k[G]`-module with a `B`-module structure on which `G` acts semilinearly. If `V` is projective
over `k`, then it is projective over `k[G]`: multiplication by `c` has sum of conjugates
`∑_g g⁻¹ c (g ·)` equal to the identity. -/
theorem projective_of_sum_smul_eq_one [Module.Projective k V] (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (hV : ∀ (g : G) (b : B) (v : V), single g (1 : k) • b • v = (g • b) • single g (1 : k) • v) :
    Module.Projective (MonoidAlgebra k G) V :=
  have ⟨_, hc⟩ := hc
  have ⟨_, hφ⟩ := exists_sumOfConjugates_eq_id hc hV
  moduleProjective_of_sumOfConjugates_eq_id hφ

end Split

section CommGroup

variable {k B G V : Type*} [CommRing k] [Semiring B] [CommGroup G] [Fintype G] [MulAction G B]
  [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k G) V]
  [IsScalarTower k (MonoidAlgebra k G) V] [Module B V] [SMulCommClass k B V]

/-- **Semilinear modules over a ring with a trace-one element are flat over the group algebra.**
For a finite commutative group `G` acting on `B` with an element of trace `∑ g, g • c = 1`, a
`k[G]`-module `V` with a `B`-module structure on which `G` acts semilinearly is flat over `k[G]` as
soon as it is flat over `k`: it is a retract of the induced module `k[G] ⊗[k] V`. -/
theorem flat_of_sum_smul_eq_one [Module.Flat k V] (hc : ∃ c : B, ∑ g : G, g • c = 1)
    (hV : ∀ (g : G) (b : B) (v : V), single g (1 : k) • b • v = (g • b) • single g (1 : k) • v) :
    Module.Flat (MonoidAlgebra k G) V :=
  have ⟨_, hc⟩ := hc
  have ⟨_, hφ⟩ := exists_sumOfConjugates_eq_id hc hV
  have ⟨_, hσ⟩ := exists_rightInverse_of_sumOfConjugates_eq_id hφ
    (tensorSMul k (MonoidAlgebra k G) V) (TensorProduct.mk k _ V 1) fun v ↦ by simp
  .of_retract _ _ (LinearMap.ext hσ)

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

end CommGroup

end TauCeti.MonoidAlgebra
