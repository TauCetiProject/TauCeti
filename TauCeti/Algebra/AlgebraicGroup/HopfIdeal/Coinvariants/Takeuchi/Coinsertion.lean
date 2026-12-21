/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Coinvariants

/-!
# Hopf subalgebras are recovered from the Hopf ideals they generate

Let `H` be a commutative Hopf algebra over a field `k`, the coordinate ring of an affine group
`G`. A Hopf subalgebra `B` of `H` is the algebra of right coinvariants of the Hopf ideal `H·B⁺`
that its augmentation ideal generates. Geometrically, `B` is the coordinate ring of a quotient
`G → Spec B`, the ideal `H·B⁺` cuts out the kernel `N` of that quotient map, and the theorem says
that the functions on `G` invariant under `N` are exactly the functions pulled back from `Spec B`.
More generally, for every homomorphism `φ : G → Q` of affine groups, the functions on `G`
invariant under the kernel of `φ` are the pullbacks of functions on `Q`.

Consequently the Takeuchi Galois connection
`TauCeti.CommHopfAlgCat.gc_kernelHopfIdeal_coinvariants` is a Galois coinsertion: `B ↦ H·B⁺` is
an order embedding of the Hopf subalgebras of `H` into its normal Hopf ideals, with left inverse
`I ↦ H^{co H/I}`. Its image consists of the normal Hopf ideals that are kernel Hopf ideals of
morphisms into `H`, by
`TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι_eq_iff_exists_kernelHopfIdeal_eq`. Every
normal Hopf ideal is one, by `TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι`, so that the
embedding is the order isomorphism
`TauCeti.CommHopfAlgCat.HopfSubalgebra.orderIsoNormalHopfIdeal`.

No hypothesis is put on `H`: it need not be reduced or of finite type. The input is that `H` is
faithfully flat over each of its Hopf subalgebras
(`CommHopfAlgCat.Hom.faithfullyFlat_of_injective`), so that faithfully flat descent
(`TauCeti.CommHopfAlgCat.coinvariants_kernelHopfIdeal_eq_range`) applies to the inclusion of `B`.
For example, in characteristic `p` the Hopf subalgebra `k[t ^ p]` of the coordinate ring
`k[t] ⧸ (t ^ p ^ 2 - 1)` of `μ_{p²}` generates the Hopf ideal `(t ^ p - 1)` of `μ_p`, whose
coinvariants are `k[t ^ p]` again.

## Main declarations

* `TauCeti.CommHopfAlgCat.coinvariants_kernelHopfIdeal_hopfSubalgebraι`: a Hopf subalgebra is the
  algebra of coinvariants of the Hopf ideal it generates.
* `TauCeti.CommHopfAlgCat.coinvariants_kernelHopfIdeal`: the coinvariants of the kernel Hopf ideal
  of a morphism are its range.
* `TauCeti.CommHopfAlgCat.gciKernelHopfIdealCoinvariants`: the Takeuchi Galois connection is a
  Galois coinsertion.
* `TauCeti.CommHopfAlgCat.kernelHopfIdeal_hopfSubalgebraι_eq_augmentation_iff`: a Hopf
  subalgebra generates the augmentation ideal exactly when it is all of `H`.

## References

* M. Takeuchi, *A correspondence between Hopf ideals and sub-Hopf algebras*, Manuscripta Math.
  **7** (1972), 251–270, Theorem 3.1, Corollary 3.10 and Theorem 4.3.
* J. S. Milne, *Algebraic Groups* (2017), §5.c.
-/

public section

namespace TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{u} k}

/-- **Takeuchi correspondence, subalgebra side.** A Hopf subalgebra `B` of a commutative Hopf
algebra `H` over a field is the algebra of right coinvariants of the Hopf ideal `H·B⁺` it
generates. Neither `H` nor `B` needs to be reduced or of finite type. Not a `simp` lemma: `simp`
proves it with `coinvariants_kernelHopfIdeal` and `range_hopfSubalgebraι`. -/
theorem coinvariants_kernelHopfIdeal_hopfSubalgebraι {B : Subalgebra k H}
    (hB : B.IsHopfSubalgebra) : (kernelHopfIdeal (hopfSubalgebraι hB)).coinvariants = B := by
  rw [coinvariants_kernelHopfIdeal_eq_range (hopfSubalgebraι hB)
    ((hopfSubalgebraι hB).faithfullyFlat_of_injective (hopfSubalgebraι_injective hB)),
    range_hopfSubalgebraι]

/-- The functions invariant under the kernel of a homomorphism of affine groups over a field are
precisely the pullbacks of functions on its target: the coinvariants of the kernel Hopf ideal of a
morphism `f : K ⟶ H` of commutative Hopf algebras over a field are the range of `f`. -/
@[simp]
theorem coinvariants_kernelHopfIdeal (f : K ⟶ H) :
    (kernelHopfIdeal f).coinvariants = f.hom.toAlgHom.range := by
  have hB := Subalgebra.IsHopfSubalgebra.range f.hom
  have hmem (x : K) : f.hom x ∈ (f.hom : K →ₐ[k] H).range := AlgHom.mem_range_self _ x
  -- The corestriction of `f` to its range is surjective, so `f` and the inclusion of the range
  -- have the same kernel Hopf ideal.
  have hsurj : Function.Surjective (liftHopfSubalgebra hB f hmem).hom := fun y ↦ by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨x, Subtype.ext ((coe_liftHopfSubalgebra_apply hB f hmem x).trans hx)⟩
  rw [← coinvariants_kernelHopfIdeal_hopfSubalgebraι hB,
    ← kernelHopfIdeal_comp_of_surjective _ hsurj, liftHopfSubalgebra_comp_hopfSubalgebraι]

/-- A Hopf subalgebra is recovered from the normal Hopf ideal it generates. -/
@[simp]
theorem HopfSubalgebra.coinvariants_kernelHopfIdeal (B : HopfSubalgebra H) :
    B.kernelHopfIdeal.coinvariants = B :=
  Subtype.ext <| by
    rw [NormalHopfIdeal.coe_coinvariants, HopfSubalgebra.coe_kernelHopfIdeal,
      coinvariants_kernelHopfIdeal_hopfSubalgebraι]

/-- **The Takeuchi Galois connection is a Galois coinsertion.** For a commutative Hopf algebra
`H` over a field, `B ↦ H·B⁺` embeds the Hopf subalgebras of `H` into its normal Hopf ideals, and
`I ↦ H^{co H/I}` is a left inverse. Geometrically, a quotient of an affine group is determined by
its kernel. -/
noncomputable def gciKernelHopfIdealCoinvariants :
    GaloisCoinsertion (HopfSubalgebra.kernelHopfIdeal (H := H)) NormalHopfIdeal.coinvariants :=
  gc_kernelHopfIdeal_coinvariants.toGaloisCoinsertion fun B ↦
    B.coinvariants_kernelHopfIdeal.le

/-- A Hopf subalgebra `B` of `H` generates the augmentation ideal of `H` exactly when `B = H`:
the kernel of the quotient map `G → Spec B` is trivial exactly when the map is an isomorphism. -/
theorem kernelHopfIdeal_hopfSubalgebraι_eq_augmentation_iff {B : Subalgebra k H}
    (hB : B.IsHopfSubalgebra) :
    kernelHopfIdeal (hopfSubalgebraι hB) = HopfIdeal.augmentation k H ↔ B = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ kernelHopfIdeal_eq_augmentation_of_surjective _ fun x ↦ ?_⟩
  · rw [← coinvariants_kernelHopfIdeal_hopfSubalgebraι hB, h,
      HopfIdeal.coinvariants_augmentation]
  · exact ⟨⟨x, h ▸ Algebra.mem_top⟩, hopfSubalgebraι_apply hB _⟩

end TauCeti.CommHopfAlgCat
