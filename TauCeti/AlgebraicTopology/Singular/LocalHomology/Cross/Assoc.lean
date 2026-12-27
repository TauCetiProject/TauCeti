/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Left
public import TauCeti.Topology.Homeomorph.Action
import TauCeti.AlgebraicTopology.Singular.Cubical.CrossProduct.Assoc
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross.Cubical

/-!
# Associativity of the local cross product

For subsets `S`, `T` and `U` of spaces `M`, `N` and `P`, the two ways of multiplying local homology
classes `a`, `b` and `c` along `S`, `T` and `U` agree: the homeomorphism
`(M × N) × P ≃ₜ M × (N × P)` carries `(a × b) × c` to `a × (b × c)`
(`TauCeti.localHomologyMap_prodAssoc_localHomologyCross_tmul`). The degrees `(p + q) + r` and
`p + (q + r)` of the two sides are equal but not definitionally so, and an `eqToHom` compares them.

At points, crossing with a class `b` at `y` and then with a class `a` at `x` is crossing with
`a × b` at `(x, y)` (`TauCeti.localHomologyCrossLeft_comp_localHomologyCrossLeft`). In this form
associativity composes the coordinate changes of an implicit atlas, each of which is a cross product
with a class in the directions normal to a zero set.

The proof represents the classes by normalized cubical chains
(`TauCeti.IsLocalCubicalRepresentative`), on which the cross product is associative on the nose
(`TauCeti.NormalizedCubicalChain.crossProduct_assoc`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (local
  orientations) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set

namespace TauCeti

variable {M N P : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- **Associativity of the local cross product.** The homeomorphism `(M × N) × P ≃ₜ M × (N × P)`
carries `(a × b) × c` to `a × (b × c)`, read in degree `p + q + r`. -/
theorem localHomologyMap_prodAssoc_localHomologyCross_tmul {S : Set M} {T : Set N} {U : Set P}
    {p q r : ℕ}
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) S p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) T q)
    (c : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) U r)
    (h : (Homeomorph.prodAssoc M N P).toContinuousMap ⁻¹' (S ×ˢ T ×ˢ U) ⊆ (S ×ˢ T) ×ˢ U :=
      fun _ hw ↦ ⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (Homeomorph.prodAssoc M N P).toContinuousMap h
        (p + q + r)
        (localHomologyCross (S ×ˢ T) U (p + q) r (localHomologyCross S T p q (a ⊗ₜ b) ⊗ₜ c)) =
      eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) (S ×ˢ T ×ˢ U))
          (Nat.add_assoc p q r).symm)
        (localHomologyCross S (T ×ˢ U) p (q + r)
          (a ⊗ₜ localHomologyCross T U q r (b ⊗ₜ c))) := by
  obtain ⟨ca, ha⟩ := exists_isLocalCubicalRepresentative S a
  obtain ⟨cb, hb⟩ := exists_isLocalCubicalRepresentative T b
  obtain ⟨cc, hc⟩ := exists_isLocalCubicalRepresentative U c
  refine (((ha.localHomologyCross hb).localHomologyCross hc).map _ h).unique ?_
  rw [NormalizedCubicalChain.crossProduct_assoc]
  exact (ha.localHomologyCross (hb.localHomologyCross hc)).cast _

/-- **Associativity of the local cross product with fixed classes.** Crossing with `b` at `y` and
then with `a` at `x` is crossing with `a × b` at `(x, y)`, followed by the homeomorphism
`(M × N) × P ≃ₜ M × (N × P)`. -/
@[reassoc]
theorem localHomologyCrossLeft_comp_localHomologyCrossLeft {x : M} {y : N} {p q : ℕ}
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set M) p)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set N) q)
    (k : ℕ) (z : P)
    (h : (Homeomorph.prodAssoc M N P).toContinuousMap ⁻¹' {(x, y, z)} ⊆ {((x, y), z)} :=
      Homeomorph.preimage_singleton_subset_of_apply_eq rfl) :
    localHomologyCrossLeft y b k z ≫ localHomologyCrossLeft x a (q + k) (y, z) =
      localHomologyCrossLeft (x, y) (localHomologyCrossLeft x a q y b) k z ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (Homeomorph.prodAssoc M N P).toContinuousMap
          h (p + q + k) ≫
        eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {(x, y, z)})
          (Nat.add_assoc p q k)) := by
  ext c
  obtain ⟨ca, ha⟩ := exists_isLocalCubicalRepresentative {x} a
  obtain ⟨cb, hb⟩ := exists_isLocalCubicalRepresentative {y} b
  obtain ⟨cc, hc⟩ := exists_isLocalCubicalRepresentative {z} c
  simp only [ConcreteCategory.comp_apply]
  refine (ha.localHomologyCrossLeft (hb.localHomologyCrossLeft hc)).unique ?_
  have := (((ha.localHomologyCrossLeft hb).localHomologyCrossLeft hc).map _ h).cast
    (Nat.add_assoc p q k)
  rwa [NormalizedCubicalChain.crossProduct_assoc, NormalizedCubicalChain.cast_cast,
    NormalizedCubicalChain.cast_rfl] at this

end TauCeti
