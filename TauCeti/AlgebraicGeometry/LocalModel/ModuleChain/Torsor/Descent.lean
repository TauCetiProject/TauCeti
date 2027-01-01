/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Torsor.Chain
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Sheaf
import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Descent

/-!
# Chains of modules are the torsors under the automorphism group of the standard chain

Let `O` be a henselian discrete valuation ring, `(B, V, O_B, 𝓛)` an EL datum over `O` whose order
`O_B` has a uniformizer, and `R` an `O`-algebra. A chain of modules `M` of type `𝓛` over `R` has the
torsor `M.torsor` of isomorphisms with the standard chain, under the automorphism group scheme of
the standard chain. By `TauCeti.ELDatum.ModuleChain.torsorHomEquiv` it determines `M`. This file
shows that every torsor arises in this way, for every topology `J` on the affine site of `R` between
the Zariski and the fpqc topology. So the isomorphism classes of chains are the classes of torsors.

Let `T` be a torsor. It has a section `s` over a faithfully flat `R`-algebra `S`. The difference of
the two restrictions of `s` to `S ⊗ S` is an automorphism of the extension of scalars of the
standard chain which satisfies the cocycle condition, hence a descent datum, and `T` is the torsor
of the descended periodic system `Q`. The system `Q` is a chain because `S ⊗ Q` is isomorphic to the
standard chain and the conditions on a chain descend along `R → S`.

## Main definitions

* `TauCeti.ELDatum.ModuleChain.isoClassesEquivNonabelianH1`: the bijection between isomorphism
  classes of chains of modules and classes of torsors.

## Main results

* `TauCeti.ELDatum.PeriodicSystem.exists_forall_nonempty_iso_isoTorsor`: a torsor under the
  automorphisms of a periodic system `P` with a section over a faithfully flat algebra is the torsor
  of isomorphisms between `P` and a descended periodic system `Q`, provided that `P` and `Q` are
  locally isomorphic for the topology of the torsor.
* `TauCeti.ELDatum.ModuleChain.exists_nonempty_torsor_iso`: every torsor is the torsor of a chain
  of modules.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Theorem 3.11 and
  Proposition A.4.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 21.6.4,
  Corollary 21.6.6 and Remark 21.6.7.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing Opposite TauCeti.IntegralOrder TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

universe u

namespace TauCeti.ELDatum

attribute [local instance 10] CommAlgCat.baseAlgebra
attribute [local instance] CommAlgCat.baseScalarTower

namespace PeriodicSystem

open TauCeti.CategoryTheory.PresheafGroupoid

variable {O K B : Type*} {V : Type u} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
  {R : Type u} [CommRing R] [Algebra O R]
  {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ} {P : PeriodicSystem.{u, u} D R}
  (hJ : J ≤ CommAlgCat.fpqcTopology R)

/-- The differences of the restrictions of a section `s` of a torsor under the automorphisms of `P`
are compatible with extension of scalars. -/
private theorem mapAlgHom_sdiv (T : Sheaf.Torsor (autSheaf P (isSheaf_isoGroupoid hJ)))
    {S X A : CommAlgCat.{u} R} (s : T.sheaf.obj.obj (op (op S))) {p₁ p₂ : S ⟶ X}
    (f : X →ₐ[R] A) {a b : S ⟶ A} (ha : f.comp p₁.hom = a.hom) (hb : f.comp p₂.hom = b.hom) :
    Iso.mapAlgHom (P := P) (Q := P) f
      (T.sdiv (T.sheaf.obj.map p₂.op.op s) (T.sheaf.obj.map p₁.op.op s)) =
        T.sdiv (T.sheaf.obj.map b.op.op s) (T.sheaf.obj.map a.op.op s) := by
  obtain rfl : p₁ ≫ CommAlgCat.ofHom f = a := CommAlgCat.hom_ext ha
  obtain rfl : p₂ ≫ CommAlgCat.ofHom f = b := CommAlgCat.hom_ext hb
  refine (isoGroupoid_iso_map_apply (CommAlgCat.ofHom f).op.op _).symm.trans <|
    (autSheaf_obj_map_apply (isSheaf_isoGroupoid hJ) (CommAlgCat.ofHom f).op.op _).symm.trans ?_
  rw [T.map_sdiv, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
    ← op_comp, ← op_comp]

/-- A section `s` over an algebra `S` of a torsor under the automorphisms of `P` gives a cocycle:
the automorphism of `(S ⊗ S) ⊗ P` whose extension of scalars along a map `S ⊗ S → A` with
components `a` and `b` is the difference of the restrictions of `s` along `b` and `a`. -/
private theorem exists_isCocycle_mapAlgHom_eq
    (T : Sheaf.Torsor (autSheaf P (isSheaf_isoGroupoid hJ)))
    {S : CommAlgCat.{u} R} (s : T.sheaf.obj.obj (op (op S))) :
    ∃ g : (P.baseChange (S ⊗[R] S)).Iso (P.baseChange (S ⊗[R] S)), g.IsCocycle ∧
      ∀ {A : CommAlgCat.{u} R} (f : S ⊗[R] S →ₐ[R] A) {a b : S ⟶ A},
        f.comp includeLeft = a.hom → f.comp includeRight = b.hom →
          g.mapAlgHom f = T.sdiv (T.sheaf.obj.map b.op.op s) (T.sheaf.obj.map a.op.op s) := by
  -- The sections of the sheaf `autSheaf` over `A` are the automorphisms of `A ⊗ P`, with their
  -- group law, by definition. So the differences of sections of `T` are automorphisms here and in
  -- `hmul`.
  let g₀ : (P.baseChange (CommAlgCat.of R (S ⊗[R] S))).Iso
      (P.baseChange (CommAlgCat.of R (S ⊗[R] S))) :=
    T.sdiv (T.sheaf.obj.map (CommAlgCat.ofHom includeRight).op.op s)
      (T.sheaf.obj.map (CommAlgCat.ofHom includeLeft).op.op s)
  have hg₀ {A : CommAlgCat.{u} R} (f : S ⊗[R] S →ₐ[R] A) {a b : S ⟶ A}
      (ha : f.comp includeLeft = a.hom) (hb : f.comp includeRight = b.hom) :
      Iso.mapAlgHom (S := CommAlgCat.of R (S ⊗[R] S)) f g₀ =
        T.sdiv (T.sheaf.obj.map b.op.op s) (T.sheaf.obj.map a.op.op s) :=
    mapAlgHom_sdiv hJ T s (X := .of R (S ⊗[R] S)) f ha hb
  -- `O` acts on `CommAlgCat.of R (S ⊗[R] S)` through `R` and on `S ⊗[R] S` through the left factor.
  -- The two structures are identified by extending scalars along the identity of the `R`-algebra.
  let g : (P.baseChange (S ⊗[R] S)).Iso (P.baseChange (S ⊗[R] S)) :=
    Iso.mapAlgHom (S := CommAlgCat.of R (S ⊗[R] S)) (AlgHom.id R (S ⊗[R] S)) g₀
  have hg₃ {A : CommAlgCat.{u} R} (j : A →ₐ[R] S ⊗[R] (S ⊗[R] S)) (f : S ⊗[R] S →ₐ[R] A)
      {a b : S ⟶ A} (ha : f.comp includeLeft = a.hom) (hb : f.comp includeRight = b.hom) :
      g.mapAlgHom (j.comp f) =
        Iso.mapAlgHom j (T.sdiv (T.sheaf.obj.map b.op.op s) (T.sheaf.obj.map a.op.op s)) := by
    rw [← hg₀ f ha hb, Iso.mapAlgHom_mapAlgHom, Iso.mapAlgHom_mapAlgHom, AlgHom.comp_id]
  have hmul {A : CommAlgCat.{u} R} (j : A →ₐ[R] S ⊗[R] (S ⊗[R] S))
      (x y z : T.sheaf.obj.obj (op (op A))) :
      Iso.mapAlgHom (P := P) (Q := P) j (T.sdiv z y) *
        Iso.mapAlgHom (P := P) (Q := P) j (T.sdiv y x) = Iso.mapAlgHom j (T.sdiv z x) :=
    (Iso.mapAlgHom_mul j _ _).symm.trans (congrArg _ (T.sdiv_mul_sdiv_cancel z y x))
  refine ⟨g, ?_, fun f a b ha hb ↦ by rw [← hg₀ f ha hb, Iso.mapAlgHom_mapAlgHom, AlgHom.comp_id]⟩
  · let A₃ : CommAlgCat.{u} R := .of R (S ⊗[R] (S ⊗[R] S))
    let j : A₃ →ₐ[R] S ⊗[R] (S ⊗[R] S) := AlgHom.id R _
    -- the inclusions of the three factors
    let i₁ : S ⟶ A₃ := CommAlgCat.ofHom includeLeft
    let i₂ : S ⟶ A₃ := CommAlgCat.ofHom (includeRight.comp includeLeft)
    let i₃ : S ⟶ A₃ := CommAlgCat.ofHom (includeRight.comp includeRight)
    have h₂₃ := hg₃ j includeRight (a := i₂) (b := i₃) rfl rfl
    have h₁₂ := hg₃ j (Algebra.TensorProduct.map (.id R S) includeLeft) (a := i₁) (b := i₂)
      (Algebra.TensorProduct.map_comp_includeLeft ..)
      (Algebra.TensorProduct.map_comp_includeRight ..)
    have h₁₃ := hg₃ j (Algebra.TensorProduct.map (.id R S) includeRight) (a := i₁) (b := i₃)
      (Algebra.TensorProduct.map_comp_includeLeft ..)
      (Algebra.TensorProduct.map_comp_includeRight ..)
    rw [AlgHom.id_comp] at h₂₃ h₁₂ h₁₃
    rw [Iso.isCocycle_iff, h₂₃, h₁₂, h₁₃]
    exact hmul j _ _ _

/-- A section `s` over a flat algebra `S` of a torsor under the automorphisms of `P` gives a
periodic system `Q` with an isomorphism `q : S ⊗ P ≃ S ⊗ Q` whose restrictions differ in the same
way as those of `s`. -/
private theorem exists_iso_mapAlgHom_eq
    (T : Sheaf.Torsor (autSheaf P (isSheaf_isoGroupoid hJ))) {S : CommAlgCat.{u} R}
    [Module.Flat R S] (s : T.sheaf.obj.obj (op (op S))) :
    ∃ (Q : PeriodicSystem.{u, u} D R) (q : (P.baseChange S).Iso (Q.baseChange S)),
      ∀ {A : CommAlgCat.{u} R} (a b : S ⟶ A), q.mapAlgHom a.hom =
        (Iso.symm (T.sdiv (T.sheaf.obj.map a.op.op s) (T.sheaf.obj.map b.op.op s))).trans
          (q.mapAlgHom b.hom) := by
  obtain ⟨g, hg, hg₀⟩ := exists_isCocycle_mapAlgHom_eq hJ T s
  refine ⟨descend g, (descendIso hg).symm, fun {A} a b ↦ ?_⟩
  -- Extend `g ∘ φ₁ = φ₂` along the map `S ⊗ S → A` given by `b` and `a`.
  let m : S ⊗[R] S →ₐ[R] A := Algebra.TensorProduct.lift b.hom a.hom fun _ _ ↦ .all _ _
  have h₁ : m.comp includeLeft = b.hom := Algebra.TensorProduct.lift_comp_includeLeft ..
  have h₂ : m.comp includeRight = a.hom := Algebra.TensorProduct.lift_comp_includeRight' ..
  have h := congrArg (Iso.mapAlgHom m) (mapAlgHom_includeLeft_descendIso_trans hg)
  rw [Iso.mapAlgHom_trans, Iso.mapAlgHom_mapAlgHom, Iso.mapAlgHom_mapAlgHom,
    h₁, h₂, hg₀ m h₁ h₂] at h
  rw [Iso.mapAlgHom_symm, Iso.mapAlgHom_symm, ← h, Iso.symm_trans]

/-- **Torsors under the automorphisms of a periodic system are torsors of isomorphisms**: let `T` be
a torsor under a sheaf of groups `G` which is identified with that of automorphisms of `P`, and
suppose that `T` has a section over a faithfully flat `R`-algebra `S`. There is a periodic system
`Q` with `S ⊗ P ≃ S ⊗ Q` such that `T` is the torsor of isomorphisms between `P` and `Q`, provided
that `P` and `Q` are locally isomorphic for the topology `J` of `T`. -/
theorem exists_forall_nonempty_iso_isoTorsor {G : Sheaf J GrpCat.{u}}
    (α : G ≅ autSheaf P (isSheaf_isoGroupoid hJ)) (T : Sheaf.Torsor G)
    (S : CommAlgCat.{u} R) [Module.FaithfullyFlat R S] (s : T.sheaf.obj.obj (op (op S))) :
    ∃ Q : PeriodicSystem.{u, u} D R, Nonempty ((P.baseChange S).Iso (Q.baseChange S)) ∧
      ∀ h : (isoGroupoid D R).IsLocallyIso J P Q, Nonempty (T ≅ isoTorsor α h) := by
  -- Apply the descent to `T` with the action of the automorphisms of `P` through `α`. The sheaf of
  -- `T.ofIso α` is that of `T` by definition, so `s` is a section of it.
  obtain ⟨Q, q, hq⟩ := exists_iso_mapAlgHom_eq hJ (T.ofIso α) s
  refine ⟨Q, ⟨q⟩, fun h ↦ ?_⟩
  -- The isomorphisms form an fpqc sheaf, so the sections can be compared over the cover `S`. The
  -- presheaf of the torsor `isoTorsor α h` is that of `isoGroupoid D R`, whose sections over `A`
  -- are the isomorphisms `A ⊗ P ≃ A ⊗ Q`, by definition.
  obtain ⟨f, -⟩ := T.exists_hom_app_eq_of_sdiv_eq (Q := isoTorsor α h)
    ((isSheaf_isoGroupoid le_rfl).isSheaf_iso P Q)
    (CommAlgCat.coversTop_fpqcTopology_of_faithfullyFlat S)
    (fun _ ↦ s) (fun _ ↦ q) fun Z _ _ a b ↦ by
      refine (isoTorsor α h).eq_sdiv_of_smul_eq ?_
      rw [isoTorsor_smul, ← Sheaf.Torsor.ofIso_sdiv, isoTorsor_sheaf_obj_map_apply,
        isoTorsor_sheaf_obj_map_apply, isoGroupoid_iso_map_apply, isoGroupoid_iso_map_apply,
        isoGroupoid_symm, isoGroupoid_trans]
      exact (hq a.unop b.unop).symm
  exact ⟨asIso f⟩

end PeriodicSystem

namespace ModuleChain

variable {O V : Type u} {K B : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B]
  [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
  [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] {D : ELDatum O K B V}
  [IsFractionRing O K] [IsDomain O] [IsDiscreteValuationRing O]
  [HenselianRing O (maximalIdeal O)] {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ)
  {R : Type u} [CommRing R] [Algebra O R] {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ}
  (hJ : J ≤ CommAlgCat.fpqcTopology R) (hZ : CommAlgCat.zariskiTopology R ≤ J)

/-- **Every torsor under the automorphism group scheme of the standard chain comes from a chain of
modules**, for a topology between the Zariski and the fpqc topology. -/
theorem exists_nonempty_torsor_iso
    (T : Sheaf.Torsor (HopfAlgebra.restrictScalarsPointsSheaf (k := O) R D.autHopfAlgebra hJ)) :
    ∃ M : ModuleChain.{u, u} D R, Nonempty (M.torsor hϖ hJ hZ ≅ T) := by
  obtain ⟨S, f, hf, ⟨s⟩⟩ := CommAlgCat.exists_faithfullyFlat_nonempty hZ hJ T.sheaf T.coversTop
    (.of R R)
  have : Module.FaithfullyFlat R S := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff]
    convert hf
    exact RingHom.ext fun r ↦ (f.hom.commutes r).symm
  obtain ⟨Q, ⟨e⟩, hQ⟩ :=
    PeriodicSystem.exists_forall_nonempty_iso_isoTorsor hJ (autPointsSheafIso hϖ hJ) T S s
  have (Λ : D.Lattice) := Module.finitePresentation_of_finite O Λ.toSubmodule
  let M : ModuleChain.{u, u} D R :=
    ⟨Q, .of_baseChange S (((D.isLocallyStandard_standard R).baseChange S).of_iso e)⟩
  obtain ⟨i⟩ := hQ (M.isLocallyIso_standard hϖ hZ)
  exact ⟨M, ⟨i.symm⟩⟩

/-- **Chains of modules are classified by torsors**: for a topology between the Zariski and the fpqc
topology, the isomorphism classes of chains of modules over `R` correspond to the isomorphism
classes of torsors under the automorphism group scheme of the standard chain. The class of `M`
corresponds to the class of the torsor of isomorphisms between the standard chain and `M`. -/
def isoClassesEquivNonabelianH1 :
    _root_.Quotient (isoSetoid.{u, u} D R) ≃
      Sheaf.NonabelianH1 (HopfAlgebra.restrictScalarsPointsSheaf (k := O) R D.autHopfAlgebra hJ) :=
  .ofBijective
    (_root_.Quotient.lift (fun M ↦ .mk (M.torsor hϖ hJ hZ)) fun _ _ h ↦
      (mk_torsor_eq_mk_torsor_iff hϖ hJ hZ).2 (isoSetoid_r.1 h))
    ⟨fun x y ↦ _root_.Quotient.inductionOn₂ x y fun _ _ h ↦
      _root_.Quotient.sound (isoSetoid_r.2 ((mk_torsor_eq_mk_torsor_iff hϖ hJ hZ).1 h)),
    fun x ↦ x.ind fun T ↦ by
      obtain ⟨M, i⟩ := exists_nonempty_torsor_iso hϖ hJ hZ T
      exact ⟨_root_.Quotient.mk _ M, Sheaf.NonabelianH1.mk_eq_mk_iff.2 i⟩⟩

@[simp]
theorem isoClassesEquivNonabelianH1_mk (M : ModuleChain.{u, u} D R) :
    isoClassesEquivNonabelianH1 hϖ hJ hZ (_root_.Quotient.mk _ M) = .mk (M.torsor hϖ hJ hZ) :=
  (rfl)

@[simp]
theorem isoClassesEquivNonabelianH1_symm_mk_torsor (M : ModuleChain.{u, u} D R) :
    (isoClassesEquivNonabelianH1 hϖ hJ hZ).symm (.mk (M.torsor hϖ hJ hZ)) =
      _root_.Quotient.mk _ M :=
  (Equiv.symm_apply_eq _).2 (isoClassesEquivNonabelianH1_mk hϖ hJ hZ M).symm

/-- The bijection with classes of torsors sends the class of the standard chain to the trivial
class. -/
theorem isoClassesEquivNonabelianH1_mk_standard :
    isoClassesEquivNonabelianH1 hϖ hJ hZ (_root_.Quotient.mk _ (.standard D R)) = 1 :=
  (isoClassesEquivNonabelianH1_mk hϖ hJ hZ _).trans <| (mk_torsor_eq_one_iff hϖ hJ hZ).2 ⟨.refl _⟩

end ModuleChain

end TauCeti.ELDatum
