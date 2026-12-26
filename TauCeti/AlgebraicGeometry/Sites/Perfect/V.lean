/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.WittVector
public import TauCeti.AlgebraicGeometry.Sites.Perfect
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.Algebra.Category.Ring.Pushout
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.VCover

/-!
# The v-topology on perfect affine schemes

Let `p` be a prime. The opposite of the category of perfect rings in which `p = 0`
(`TauCeti.isPerfectFpAlgebra p`) is the category of perfect affine schemes of characteristic `p`.
The v-topology on it is the topology in which a sieve on `Spec A` covers if it contains a finite
family `Spec B i ⟶ Spec A` such that `A → ∏ B i` is a v-cover of rings
(`RingHom.IsVCover`): every map from the spectrum of a valuation ring to `Spec A` lifts to some
`Spec B i` after an extension of the valuation ring. It is finer than the fpqc topology.

The structure presheaf `op A ↦ A` is a sheaf for the v-topology. This is special to perfect rings:
for instance, a surjection with nilpotent kernel is a v-cover. Hence `op A ↦ Wₙ(A)` and
`op A ↦ W(A)` are sheaves for the v-topology.

The topology `CategoryTheory.Functor.vTopology` of a category with underlying topological spaces is
defined by a different condition, that quasicompact opens are covered by images of quasicompact
opens. For affine schemes this only says that finitely many members are jointly surjective, which is
weaker: the spectrum of a valuation ring of rank one is not v-covered by its two points.

## Main declarations

* `TauCeti.perfectVTopology p`: the v-topology on perfect affine schemes.
* `TauCeti.mem_perfectVTopology_iff`: the covering sieves.
* `TauCeti.ofArrows_mem_perfectVTopology`: finite v-covering families generate covering sieves.
* `TauCeti.perfectFpqcTopology_le_perfectVTopology`: fpqc coverings are v-coverings.
* `TauCeti.isSheaf_perfectVTopology_iff`: the sheaf condition can be checked on finite v-covering
  families.
* `TauCeti.isSheaf_perfectVTopology_forget`: the structure presheaf is a v-sheaf.
* `TauCeti.isSheaf_perfectVTopology_truncatedWittVector`,
  `TauCeti.isSheaf_perfectVTopology_wittVector`: Witt vectors of finite length, and all Witt
  vectors, of the structure presheaf are v-sheaves.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1 for the v-topology and Theorem 4.1 for the v-sheaf property of the
  structure presheaf.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- The v-topology on perfect affine schemes of characteristic `p`: a sieve on `op A` covers if it
contains a finite family `f i : A ⟶ B i` for which `A → ∏ B i` is a v-cover. -/
def perfectVTopology : GrothendieckTopology (isPerfectFpAlgebra.{u} p).FullSubcategoryᵒᵖ where
  sieves X := {S | ∃ (n : ℕ) (B : Fin n → (isPerfectFpAlgebra.{u} p).FullSubcategory)
    (f : ∀ i, X.unop ⟶ B i), (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover ∧ ∀ i, S (f i).op}
  top_mem' X := ⟨1, fun _ ↦ X.unop, fun _ ↦ 𝟙 _,
    RingHom.isVCover_pi_iff.{u, 0}.2 fun V _ _ _ φ ↦
      ⟨0, V, ‹_›, ‹_›, ‹_›, RingHom.id V, φ, Function.injective_id, inferInstance, rfl⟩,
    fun _ ↦ trivial⟩
  pullback_stable' X Y S g := by
    rintro ⟨n, B, f, hf, hS⟩
    refine ⟨n, _, fun i ↦ pushout.inr (f i) g.unop, RingHom.IsVCover.pi_of_isPushout.{u, 0} hf
      fun i ↦ IsPushout.map (isPerfectFpAlgebra p).ι (.of_hasPushout (f i) g.unop), fun i ↦ ?_⟩
    have h : (pushout.inr (f i) g.unop).op ≫ g = (pushout.inl (f i) g.unop).op ≫ (f i).op :=
      congrArg Quiver.Hom.op (pushout.condition (f := f i) (g := g.unop)).symm
    rw [Sieve.pullback_apply, h]
    exact S.downward_closed (hS i) _
  transitive' X S := by
    rintro ⟨n, B, f, hf, hS⟩ T hT
    choose m C g hg hgT using fun i ↦ hT (hS i)
    -- The composites `X.unop ⟶ B i ⟶ C i j`, indexed by `Fin N`.
    let e := (Fintype.equivFin (Σ i, Fin (m i))).symm
    exact ⟨_, fun k ↦ C (e k).1 (e k).2, fun k ↦ f (e k).1 ≫ g (e k).1 (e k).2,
      (RingHom.IsVCover.pi_sigma.{u, 0, 0} hf hg).pi_comp_of_surjective.{u, 0, 0} e.surjective,
      fun k ↦ hgT _ _⟩

variable {p}

/-- **Covering sieves of the v-topology on perfect affine schemes.** A sieve on `op A` covers
exactly when it contains a finite family `f i : A ⟶ B i` such that `A → ∏ B i` is a v-cover. -/
theorem mem_perfectVTopology_iff {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    {S : Sieve (op A)} :
    S ∈ perfectVTopology p (op A) ↔
      ∃ (n : ℕ) (B : Fin n → (isPerfectFpAlgebra.{u} p).FullSubcategory) (f : ∀ i, A ⟶ B i),
        (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover ∧ ∀ i, S (f i).op :=
  Iff.rfl

/-- If `f i : A ⟶ B i` are finitely many maps of perfect rings such that `A → ∏ B i` is a v-cover,
then a sieve containing all of them covers in the v-topology. The index type is in `Type`, so that
`∏ B i` is in the universe of `A`, as `RingHom.IsVCover` requires. -/
theorem mem_perfectVTopology_of_isVCover {ι : Type} [_root_.Finite ι]
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    {B : ι → (isPerfectFpAlgebra.{u} p).FullSubcategory} {f : ∀ i, A ⟶ B i}
    (hf : (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover) {S : Sieve (op A)} (hS : ∀ i, S (f i).op) :
    S ∈ perfectVTopology p (op A) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact mem_perfectVTopology_iff.2 ⟨n, fun k ↦ B (e.symm k), fun k ↦ f (e.symm k),
    hf.pi_comp_of_surjective.{u, 0, 0} e.symm.surjective, fun k ↦ hS _⟩

/-- A finite family `f i : A ⟶ B i` of maps of perfect rings such that `A → ∏ B i` is a v-cover
generates a covering sieve of the v-topology. -/
theorem ofArrows_mem_perfectVTopology {ι : Type} [_root_.Finite ι]
    {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}
    {B : ι → (isPerfectFpAlgebra.{u} p).FullSubcategory} {f : ∀ i, A ⟶ B i}
    (hf : (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover) :
    Sieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op) ∈ perfectVTopology p (op A) :=
  mem_perfectVTopology_of_isVCover hf fun i ↦ Sieve.ofArrows_mk _ _ i

/-- **fpqc coverings are v-coverings.** -/
theorem perfectFpqcTopology_le_perfectVTopology :
    perfectFpqcTopology.{u} p ≤ perfectVTopology p := by
  intro X S hS
  obtain ⟨n, B, f, hf, hS⟩ := mem_perfectFpqcTopology_iff.1 hS
  exact mem_perfectVTopology_iff.2 ⟨n, B, f, .of_faithfullyFlat hf, hS⟩

/-- **Sheaves for the v-topology on perfect affine schemes.** A presheaf is a sheaf for the
v-topology exactly when it satisfies the sheaf condition for all finite families `f i : A ⟶ B i`
such that `A → ∏ B i` is a v-cover. -/
theorem isSheaf_perfectVTopology_iff {P : (isPerfectFpAlgebra.{u} p).FullSubcategoryᵒᵖᵒᵖ ⥤ Type*} :
    Presieve.IsSheaf (perfectVTopology p) P ↔
      ∀ (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) (n : ℕ)
        (B : Fin n → (isPerfectFpAlgebra.{u} p).FullSubcategory) (f : ∀ i, A ⟶ B i),
        (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover →
          Presieve.IsSheafFor P (.ofArrows (fun i ↦ op (B i)) fun i ↦ (f i).op) := by
  refine ⟨fun h A n B f hf ↦ (Presieve.isSheafFor_iff_generate _).2
    (h _ (ofArrows_mem_perfectVTopology hf)), fun h X S hS ↦ ?_⟩
  obtain ⟨n, B, f, hf, hS⟩ := mem_perfectVTopology_iff.1 hS
  -- The sieve is a sheaf sieve because the finite family is a sheaf family, and stays separated
  -- after base change.
  refine Presieve.isSheafFor_of_factorsThru P ?_ (h _ _ _ _ hf) fun Y g _ ↦
    ⟨.ofArrows _ fun i ↦ (pushout.inr (f i) g.unop).op, (h _ _ _ _ ?_).isSeparatedFor, ?_⟩
  · rintro _ _ ⟨i⟩
    exact ⟨_, 𝟙 _, _, hS i, Category.id_comp _⟩
  · exact RingHom.IsVCover.pi_of_isPushout.{u, 0} hf
      fun i ↦ IsPushout.map (isPerfectFpAlgebra p).ι (.of_hasPushout (f i) g.unop)
  · rintro _ _ ⟨i⟩
    exact ⟨_, (pushout.inl (f i) g.unop).op, _, ⟨i⟩, congrArg Quiver.Hom.op pushout.condition⟩

variable (p) in
/-- **The structure presheaf is a sheaf for the v-topology.** The presheaf `op A ↦ A` on perfect
affine schemes of characteristic `p` is a sheaf for the v-topology. -/
theorem isSheaf_perfectVTopology_forget :
    Presheaf.IsSheaf (perfectVTopology.{u} p)
      ((unopUnop _ ⋙ (isPerfectFpAlgebra p).ι) ⋙ forget CommRingCat) := by
  rw [isSheaf_iff_isSheaf_of_type, isSheaf_perfectVTopology_iff]
  intro A n B f hf
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  have hA := isPerfectFpAlgebra_iff.1 A.property
  have := hA.1
  have (i : Fin n) : IsReduced (B i).obj :=
    have := (isPerfectFpAlgebra_iff.1 (B i).property).1
    isReduced_of_perfectRing _ p
  -- By definition, the sections of the presheaf over `op A` are the elements of `A`, and its
  -- restriction map along `(f i).op` is the ring homomorphism `(f i).hom.hom`.
  refine RingHom.IsVCover.existsUnique_forall_apply_eq.{u, 0} hf p hA.2 fun i j K _ g₁ g₂ h ↦ ?_
  -- `x i` and `x j` agree in the pushout of `B i` and `B j` over `A`, through which `g₁` and `g₂`
  -- factor.
  have hP := IsPushout.map (isPerfectFpAlgebra p).ι (.of_hasPushout (f i) (f j))
  -- The restriction maps along the two coprojections are their underlying ring homomorphisms, again
  -- by definition.
  have hij : (pushout.inl (f i) (f j)).hom.hom (x i) = (pushout.inr (f i) (f j)).hom.hom (x j) :=
    hx i j _ (pushout.inl (f i) (f j)).op (pushout.inr (f i) (f j)).op
      (congrArg Quiver.Hom.op pushout.condition)
  obtain ⟨d, h₁, h₂⟩ := hP.exists_desc (CommRingCat.ofHom g₁) (CommRingCat.ofHom g₂)
    (CommRingCat.hom_ext h)
  rw [← CommRingCat.hom_ofHom g₁, ← CommRingCat.hom_ofHom g₂, ← h₁, ← h₂, CommRingCat.hom_comp,
    CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply]
  exact congrArg d.hom hij

variable (p) in
/-- **Witt vectors of finite length form a sheaf for the v-topology.** The presheaf `op A ↦ Wₙ(A)`
on perfect affine schemes of characteristic `p` is a sheaf for the v-topology. -/
theorem isSheaf_perfectVTopology_truncatedWittVector (n : ℕ) :
    Presheaf.IsSheaf (perfectVTopology.{u} p) ((unopUnop _ ⋙ (isPerfectFpAlgebra p).ι) ⋙
      CommRingCat.truncatedWittVector p n ⋙ forget CommRingCat) :=
  CommRingCat.isSheaf_comp_truncatedWittVector_comp_forget p (isSheaf_perfectVTopology_forget p) n

variable (p) in
/-- **Witt vectors form a sheaf for the v-topology.** The presheaf `op A ↦ W(A)` on perfect affine
schemes of characteristic `p` is a sheaf for the v-topology. -/
theorem isSheaf_perfectVTopology_wittVector :
    Presheaf.IsSheaf (perfectVTopology.{u} p) ((unopUnop _ ⋙ (isPerfectFpAlgebra p).ι) ⋙
      CommRingCat.wittVector p ⋙ forget CommRingCat) :=
  CommRingCat.isSheaf_comp_wittVector_comp_forget p (isSheaf_perfectVTopology_forget p)

end TauCeti
