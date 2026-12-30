/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline
public import TauCeti.RingTheory.Prismatic.Site.Relative

/-!
# Examples for the site of bounded prisms

On the site of bounded prisms:

* the two projections from a product of nonzero bounded prisms generate a covering sieve, although
  neither of them is faithfully flat;
* the empty sieve covers the zero prism, and every sheaf of rings takes the zero prism to the zero
  ring;
* the empty family of maps out of a bounded prism is jointly faithfully flat exactly when that prism
  is zero.

On the affine relative prismatic site `(R/A)_Δ` of a bounded prism `(A, I)`:

* for `R = A ⧸ I` the object `(A, id, id)` is final;
* every object `(B, J)` has `J = I B`, and the structure presheaves take the values `B` and `B ⧸ J`;
* restriction along the identity of `R` is the identity.
-/

public section

universe u v

open CategoryTheory Opposite

namespace TauCeti.PrismaticSiteChecks

variable {p : ℕ} [Fact p.Prime]

section Absolute

variable (X Y : BoundedPrismCat.{u} p)

/-- `O(B, J) = B` and `Ō(B, J) = B ⧸ J`. -/
example : (BoundedPrismCat.structurePresheaf p).obj (op (op X)) = CommRingCat.of X.obj ∧
    (BoundedPrismCat.reducedStructurePresheaf p).obj (op (op X)) =
      CommRingCat.of (X.obj ⧸ X.obj.prism.ideal) :=
  ⟨BoundedPrismCat.structurePresheaf_obj, BoundedPrismCat.reducedStructurePresheaf_obj⟩

/-- The identity of a bounded prism is a covering. -/
example : Sieve.generate (Presieve.singleton (𝟙 X).op) ∈
    BoundedPrismCat.flatTopology p (op X) :=
  BoundedPrismCat.generate_singleton_mem_flatTopology
    (Prism.Hom.isFaithfullyFlat_id _)

/-- For two nonzero bounded prisms the two projections from their product generate a covering sieve,
and neither of them is faithfully flat. -/
example [Nontrivial X.obj] [Nontrivial Y.obj] :
    Sieve.ofArrows (fun b ↦ op (cond b X Y)) (fun b ↦ (X.prodProj Y b).op) ∈
        BoundedPrismCat.flatTopology p (op (X.prod Y)) ∧
      ¬ (Prism.Hom.fst X.obj.prism Y.obj.prism).IsFaithfullyFlat ∧
      ¬ (Prism.Hom.snd X.obj.prism Y.obj.prism).IsFaithfullyFlat :=
  ⟨X.ofArrows_prod_mem_flatTopology Y,
    fun h ↦ not_subsingleton _ ((Prism.Hom.isFaithfullyFlat_fst_iff _ _).1 h),
    fun h ↦ not_subsingleton _ ((Prism.Hom.isFaithfullyFlat_snd_iff _ _).1 h)⟩

/-- The first projection from the product of two copies of the prism `(ℤ_p, (p))` is not faithfully
flat. -/
example : ¬ (Prism.Hom.fst (Prism.padicInt (p := p)) Prism.padicInt).IsFaithfullyFlat :=
  fun h ↦ not_subsingleton ℤ_[p] ((Prism.Hom.isFaithfullyFlat_fst_iff _ _).1 h)

/-- The empty sieve covers the zero prism, and every sheaf of rings takes the zero prism to the zero
ring. -/
example [Subsingleton X.obj]
    (F : Sheaf (BoundedPrismCat.flatTopology.{u} p) CommRingCat.{v}) :
    ⊥ ∈ BoundedPrismCat.flatTopology p (op X) ∧ Subsingleton (F.obj.obj (op (op X))) :=
  ⟨BoundedPrismCat.bot_mem_flatTopology, BoundedPrismCat.subsingleton_sheaf_obj F⟩

/-- The empty family of maps out of a bounded prism is jointly faithfully flat exactly when that
prism is zero. -/
example {Y : Empty → BoundedPrismCat.{u} p} (f : ∀ i, X ⟶ Y i) :
    Prism.Hom.JointlyFaithfullyFlat (fun i ↦ (f i).hom) ↔ Subsingleton X.obj :=
  Prism.Hom.jointlyFaithfullyFlat_iff_of_isEmpty

end Absolute

section Relative

variable (A : BoundedPrismCat.{u} p) (R : Type v) [CommRing R]
  [Algebra (A.obj ⧸ A.obj.prism.ideal) R]

/-- For `R = A ⧸ I` the object `(A, id, id)` is final in the site `((A ⧸ I)/A)_Δ`. -/
example : Nonempty (Limits.IsTerminal (op (RelativePrismCat.base A))) :=
  ⟨RelativePrismCat.isTerminalOpBase A⟩

/-- `O(B) = B` and `Ō(B) = B ⧸ J`, where `J = I B`. -/
example (X : RelativePrismCat A R) :
    ((RelativePrismCat.structurePresheaf A R).obj (op (op X)) : Type u) = X.prism.obj ∧
      ((RelativePrismCat.reducedStructurePresheaf A R).obj (op (op X)) : Type u) =
        (X.prism.obj ⧸ X.prism.obj.prism.ideal) ∧
      A.obj.prism.ideal.map (Prism.Hom.toRingHom X.structureMap.hom) = X.prism.obj.prism.ideal :=
  ⟨RelativePrismCat.coe_structurePresheaf_obj _,
    RelativePrismCat.coe_reducedStructurePresheaf_obj _, Prism.Hom.map_ideal_eq _⟩

/-- For a map of prisms `(A, I) → (B, J)` the ideal `J` is not strictly larger than `I B`. -/
example {B C : Type*} [CommRing B] [CommRing C] [DeltaRing p B] [DeltaRing p C] {P : Prism p B}
    {Q : Prism p C} (f : Prism.Hom P Q) : ¬ P.ideal.map f.toRingHom < Q.ideal :=
  fun h ↦ h.ne f.map_ideal_eq

/-- Restriction along the identity is the identity, and restriction is compatible with the functors
to the site of bounded prisms. -/
example {S : Type v} [CommRing S] [Algebra (A.obj ⧸ A.obj.prism.ideal) S]
    (φ : R →ₐ[A.obj ⧸ A.obj.prism.ideal] S) :
    RelativePrismCat.restrict (AlgHom.id _ R) = 𝟭 (RelativePrismCat A R) ∧
      RelativePrismCat.restrict φ ⋙ RelativePrismCat.forget A R = RelativePrismCat.forget A S :=
  ⟨RelativePrismCat.restrict_id A R, RelativePrismCat.restrict_comp_forget φ⟩

end Relative

end TauCeti.PrismaticSiteChecks
