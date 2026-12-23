/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.FieldTheory.Perfect
import TauCeti.AlgebraicGeometry.Sites.Flat
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.TensorProduct
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# The fpqc topology on perfect affine schemes

Let `p` be a prime. The perfect rings in which `p = 0` form a full subcategory
`TauCeti.isPerfectFpAlgebra p` of commutative rings which is closed under pushouts, because the
tensor product of perfect rings is perfect. Its opposite is the category of perfect affine schemes
of characteristic `p`. We give it the fpqc topology, whose covering families are the families which
are fpqc covers of schemes after applying `Spec`.

Explicitly, a family `A ⟶ B i` covers exactly when each map is flat and `A → ∏ B i` is faithfully
flat for some finite subfamily. A presheaf is a sheaf as soon as it satisfies the sheaf condition
for the finite families with faithfully flat product.

## Main declarations

* `TauCeti.isPerfectFpAlgebra p`: the perfect commutative rings in which `p = 0`, including the zero
  ring.
* `TauCeti.isPerfectFpAlgebra.of_isPushout`: such rings are closed under pushouts.
* `TauCeti.perfectFpqcPrecoverage p`, `TauCeti.perfectFpqcTopology p`: the fpqc covering families
  of perfect affine schemes, and the topology they generate. The covering families contain the
  isomorphisms and are stable under base change and composition.
* `TauCeti.ofArrows_mem_perfectFpqcPrecoverage_iff`: the description of the covering families.
* `TauCeti.isSheaf_perfectFpqcTopology_iff`: the sheaf condition can be checked on finite families
  with faithfully flat product.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct

universe u

namespace TauCeti

variable (p : ℕ)

/-- The perfect commutative rings in which `p = 0`, that is, `p = 0` and `x ↦ x ^ p` is
bijective. The zero ring is included. -/
def isPerfectFpAlgebra : ObjectProperty CommRingCat.{u} :=
  fun A ↦ PerfectRing A p ∧ (p : A) = 0

variable {p}

/-- Unfolds `TauCeti.isPerfectFpAlgebra`. -/
theorem isPerfectFpAlgebra_iff {A : CommRingCat.{u}} :
    isPerfectFpAlgebra p A ↔ PerfectRing A p ∧ (p : A) = 0 :=
  Iff.rfl

/-- The tensor product of two perfect algebras over a perfect ring, with `p = 0`, is perfect. -/
theorem isPerfectFpAlgebra.tensorProduct [Fact p.Prime] {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra A C] (hA : isPerfectFpAlgebra p (.of A))
    (hB : isPerfectFpAlgebra p (.of B)) (hC : isPerfectFpAlgebra p (.of C)) :
    isPerfectFpAlgebra p (.of (B ⊗[A] C)) := by
  have h0 : (p : B ⊗[A] C) = 0 := by
    rw [← map_natCast (algebraMap A (B ⊗[A] C)), show (p : A) = 0 from hA.2, map_zero]
  refine ⟨?_, h0⟩
  rcases subsingleton_or_nontrivial (B ⊗[A] C) with h | h
  · exact ⟨fun _ _ _ ↦ h.elim _ _, fun x ↦ ⟨x, h.elim _ _⟩⟩
  -- `A`, `B` and `C` map to the nontrivial ring `B ⊗[A] C`, so they have characteristic `p`.
  have := (algebraMap A (B ⊗[A] C)).domain_nontrivial
  have := (algebraMap B (B ⊗[A] C)).domain_nontrivial
  have := (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).toRingHom.domain_nontrivial
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hA.2
  have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hB.2
  have : CharP C p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hC.2
  have : PerfectRing A p := hA.1
  have : PerfectRing B p := hB.1
  have : PerfectRing C p := hC.1
  exact Algebra.TensorProduct.perfectRing p

instance : (isPerfectFpAlgebra.{u} p).IsClosedUnderIsomorphisms where
  of_iso {A B} e h := by
    have := h.1
    exact ⟨e.commRingCatIsoToRingEquiv.toMulEquiv.perfectRing p,
      by rw [← map_natCast e.hom.hom, h.2, map_zero]⟩

/-- A pushout of perfect rings with `p = 0` is perfect. -/
theorem isPerfectFpAlgebra.of_isPushout [Fact p.Prime] {A B C P : CommRingCat.{u}} {f : A ⟶ B}
    {g : A ⟶ C} {inl : B ⟶ P} {inr : C ⟶ P} (h : IsPushout f g inl inr)
    (hA : isPerfectFpAlgebra p A) (hB : isPerfectFpAlgebra p B) (hC : isPerfectFpAlgebra p C) :
    isPerfectFpAlgebra p P := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  exact (isPerfectFpAlgebra p).prop_of_iso
    ((CommRingCat.isPushout_tensorProduct A B C).isoIsPushout _ _ h) (hA.tensorProduct hB hC)

instance [Fact p.Prime] : (isPerfectFpAlgebra.{u} p).IsClosedUnderColimitsOfShape WalkingSpan := by
  refine ⟨fun _ ⟨h⟩ ↦ ?_⟩
  exact .of_isPushout (.of_isColimit_cocone h.isColimit) (h.prop_diag_obj _) (h.prop_diag_obj _)
    (h.prop_diag_obj _)

variable (p) in
/-- The fpqc covering families of perfect affine schemes of characteristic `p`: the families which
become fpqc coverings of schemes after applying `Spec`. -/
noncomputable def perfectFpqcPrecoverage :
    Precoverage (isPerfectFpAlgebra.{u} p).FullSubcategoryᵒᵖ :=
  Scheme.fpqcPrecoverage.comap ((isPerfectFpAlgebra p).ι.op ⋙ Scheme.Spec)

instance : (perfectFpqcPrecoverage.{u} p).HasIsos := by
  unfold perfectFpqcPrecoverage
  infer_instance

instance : (perfectFpqcPrecoverage.{u} p).IsStableUnderComposition := by
  unfold perfectFpqcPrecoverage
  infer_instance

instance [Fact p.Prime] : (perfectFpqcPrecoverage.{u} p).IsStableUnderBaseChange := by
  unfold perfectFpqcPrecoverage
  have : PreservesColimitsOfShape WalkingCospanᵒᵖ (isPerfectFpAlgebra.{u} p).ι :=
    preservesColimitsOfShape_of_equiv walkingCospanOpEquiv.symm _
  have := preservesLimitsOfShape_op WalkingCospan (isPerfectFpAlgebra.{u} p).ι
  infer_instance

variable (p) in
/-- The fpqc topology on perfect affine schemes of characteristic `p`, generated by the covering
families of `TauCeti.perfectFpqcPrecoverage`. -/
noncomputable def perfectFpqcTopology :
    GrothendieckTopology (isPerfectFpAlgebra.{u} p).FullSubcategoryᵒᵖ :=
  (perfectFpqcPrecoverage p).toGrothendieck

/-- A covering family generates a covering sieve of the fpqc topology on perfect affine schemes. -/
theorem generate_mem_perfectFpqcTopology {X : (isPerfectFpAlgebra.{u} p).FullSubcategoryᵒᵖ}
    {R : Presieve X} (hR : R ∈ perfectFpqcPrecoverage p X) :
    Sieve.generate R ∈ perfectFpqcTopology p X :=
  Precoverage.generate_mem_toGrothendieck hR

section

variable {ι : Type*} {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
  {B : ι → (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : ∀ i, A ⟶ B i)

/-- A family `f i : A ⟶ B i` of maps of perfect rings is an fpqc covering of perfect affine schemes
exactly when all `f i` are flat and `A → ∏ B i` is faithfully flat for a finite subfamily. -/
theorem ofArrows_mem_perfectFpqcPrecoverage_iff :
    Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op) ∈ perfectFpqcPrecoverage p (op A) ↔
      (∀ i, (f i).hom.hom.Flat) ∧
        ∃ s : Finset ι, (RingHom.pi fun i : s ↦ (f i).hom.hom).FaithfullyFlat := by
  rw [perfectFpqcPrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  exact ofArrows_specMap_mem_fpqcPrecoverage_iff fun i ↦ (f i).hom

/-- A finite family `f i : A ⟶ B i` of maps of perfect rings is an fpqc covering of perfect affine
schemes exactly when `A → ∏ B i` is faithfully flat. -/
theorem ofArrows_mem_perfectFpqcPrecoverage_iff_faithfullyFlat [_root_.Finite ι] :
    Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op) ∈ perfectFpqcPrecoverage p (op A) ↔
      (RingHom.pi fun i ↦ (f i).hom.hom).FaithfullyFlat := by
  have := Fintype.ofFinite ι
  rw [ofArrows_mem_perfectFpqcPrecoverage_iff, faithfullyFlat_pi_iff]
  simp only [faithfullyFlat_pi_iff]
  refine and_congr_right fun h ↦
    ⟨fun ⟨s, hs⟩ x ↦ ?_, fun h' ↦ ⟨Finset.univ, fun i ↦ h i, fun x ↦ ?_⟩⟩
  · obtain ⟨i, hi⟩ := hs.2 x
    exact ⟨i, hi⟩
  · obtain ⟨i, hi⟩ := h' x
    exact ⟨⟨i, Finset.mem_univ i⟩, hi⟩

end

/-- **Sheaves on perfect affine schemes.** A presheaf on perfect affine schemes is an fpqc sheaf
exactly when it satisfies the sheaf condition for all finite families `f i : A ⟶ B i` with
`A → ∏ B i` faithfully flat. -/
theorem isSheaf_perfectFpqcTopology_iff [Fact p.Prime]
    {P : (isPerfectFpAlgebra.{u} p).FullSubcategoryᵒᵖᵒᵖ ⥤ Type*} :
    Presieve.IsSheaf (perfectFpqcTopology p) P ↔
      ∀ (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) (n : ℕ)
        (B : Fin n → (isPerfectFpAlgebra.{u} p).FullSubcategory) (f : ∀ i, A ⟶ B i),
        (RingHom.pi fun i ↦ (f i).hom.hom).FaithfullyFlat →
          Presieve.IsSheafFor P (.ofArrows (fun i ↦ op (B i)) fun i ↦ (f i).op) := by
  rw [perfectFpqcTopology, Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  refine ⟨fun h A n B f hf ↦
    h _ ((ofArrows_mem_perfectFpqcPrecoverage_iff_faithfullyFlat f).mpr hf), fun h X R hR ↦ ?_⟩
  obtain ⟨ι, Y, f, rfl⟩ := R.exists_eq_ofArrows
  obtain ⟨-, s, hs⟩ := (ofArrows_mem_perfectFpqcPrecoverage_iff fun i ↦ (f i).unop).mp hR
  -- Index the finite subfamily by `Fin n`.
  let e := s.equivFin.symm
  have he : (RingHom.pi fun i ↦ (f (e i)).unop.hom.hom).FaithfullyFlat := by
    rw [faithfullyFlat_pi_iff] at hs ⊢
    refine ⟨fun i ↦ hs.1 (e i), fun x ↦ ?_⟩
    obtain ⟨i, hi⟩ := hs.2 x
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, hi⟩
  -- The full family is a sheaf family because the subfamily is one, and stays separated after
  -- base change.
  refine Presieve.isSheafFor_of_factorsThru (S := .ofArrows (fun i ↦ Y (e i)) fun i ↦ f (e i)) P
    ?_ (h _ _ _ _ he) fun Z g _ ↦ ⟨.ofArrows (fun i ↦ pullback g (f (e i)))
      fun i ↦ pullback.fst g (f (e i)), ?_, ?_⟩
  · rintro _ _ ⟨i⟩
    exact ⟨_, 𝟙 _, _, ⟨(e i : ι)⟩, Category.id_comp _⟩
  · refine (h _ _ _ (fun i ↦ (pullback.fst g (f (e i))).unop) ?_).isSeparatedFor
    exact (ofArrows_mem_perfectFpqcPrecoverage_iff_faithfullyFlat _).mp <|
      Precoverage.mem_coverings_of_isPullback _
        ((ofArrows_mem_perfectFpqcPrecoverage_iff_faithfullyFlat _).mpr he) g _ _
        fun i ↦ .of_hasPullback g (f (e i))
  · rintro _ _ ⟨i⟩
    exact ⟨_, pullback.snd g (f (e i)), _, ⟨i⟩, pullback.condition.symm⟩

end TauCeti
