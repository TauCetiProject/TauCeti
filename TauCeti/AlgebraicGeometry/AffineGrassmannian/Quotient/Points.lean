/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Descent
import TauCeti.CategoryTheory.Sites.Subsheaf

/-!
# Points of the loop Grassmannian over an algebra

Let `G` be the affine group over a commutative ring `k` with coordinate Hopf algebra `H`. The loop
Grassmannian `TauCeti.HopfAlgebra.loopGrassmannian k H` is a sheaf on the opposite category of
commutative `k`-algebras, so its sections are indexed by objects of a double opposite category, and
loops enter as elements of the values of the functor `TauCeti.HopfAlgebra.loopGroup`. For
computations with loops over a given commutative `k`-algebra `R`, for instance the dual numbers
`R[ε]`, this file gives the set `Gr_G(R)` directly, with loops as points `H → R⸨t⸩` and changes of
coefficients as algebra homomorphisms `R → S`.

## Main definitions

* `TauCeti.HopfAlgebra.LoopGrassmannianPoints k H R`: the set `Gr_G(R)`, with the action of the
  loops `H → R⸨t⸩`.
* `TauCeti.HopfAlgebra.loopGrassmannianMapValue f`: the map `Gr_G(R) → Gr_G(S)` of a homomorphism
  `f : R →ₐ[k] S`.
* `TauCeti.HopfAlgebra.loopGrassmannianTranslation x`: translation of `Gr_G` by a loop `x` over `k`.

## Main results

* `TauCeti.HopfAlgebra.exists_faithfullyFlat_loopGrassmannianMapValue_eq_loopGrassmannianClass`:
  every point becomes the class of a loop over one faithfully flat algebra.
* `TauCeti.HopfAlgebra.le_of_forall_loopGrassmannianClass_mem`: inclusions into an fpqc subsheaf of
  the loop Grassmannian are tested on classes of loops.
* `CommHopfAlgCat.Hom.loopGrassmannianMap_app_loopGrassmannianMapValue`: the map of loop
  Grassmannians of a homomorphism of affine groups is natural in the coefficient algebra.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.3.
-/

public section

open CategoryTheory Opposite TauCeti.FunctorOfPoints
open scoped LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u v

namespace TauCeti.HopfAlgebra

noncomputable section

variable (k : Type u) [CommRing k] (H : Type v) [Semiring H] [_root_.HopfAlgebra k H]
  (R : Type u) [CommRing R] [Algebra k R]

/-- The set `Gr_G(R)` of points of the loop Grassmannian over a commutative `k`-algebra `R`. -/
abbrev LoopGrassmannianPoints : Type (max (u + 1) v) :=
  (loopGrassmannian k H).obj.obj (op (op (CommAlgCat.of k R)))

/-- The action of `LG(R)` on `Gr_G(R)`, for loops given as points `H → R⸨t⸩`. This is the action
`instMulActionLoopGrassmannian`, in the form in which instance search finds it for such loops. -/
instance instMulActionLoopGrassmannianPoints :
    MulAction (WithConv (H →ₐ[k] R⸨X⸩)) (LoopGrassmannianPoints k H R) :=
  -- The group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after unfolding.
  instMulActionLoopGrassmannian k H (op (op (CommAlgCat.of k R)))

variable {k H R}

/-- A loop `g` sends the class of `h` to the class of `g * h`. -/
@[simp]
theorem smul_loopGrassmannianClass (g h : WithConv (H →ₐ[k] R⸨X⸩)) :
    g • loopGrassmannianClass h = loopGrassmannianClass (g * h) := by
  rw [loopGrassmannianClass_def, loopGrassmannianClass_def]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact smul_loopGrassmannianProjection_app k H (op (op (CommAlgCat.of k R))) g h

/-- A loop `g` sends the base point to the class of `g`. -/
@[simp]
theorem smul_loopGrassmannianBasePoint_eq_loopGrassmannianClass (g : WithConv (H →ₐ[k] R⸨X⸩)) :
    g • loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k R))) = loopGrassmannianClass g := by
  rw [← loopGrassmannianClass_one, smul_loopGrassmannianClass, mul_one]

/-- The action `positiveLoopPerm` of a positive loop `g : H → R⟦t⟧` is the action of `g`, regarded
as a loop `H → R⸨t⸩`. -/
theorem positiveLoopPerm_eq_mapValue_ofPowerSeriesAlg_smul (g : WithConv (H →ₐ[k] R⟦X⟧))
    (z : LoopGrassmannianPoints k H R) :
    positiveLoopPerm k H (op (op (CommAlgCat.of k R))) g z =
      AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g • z := by
  rw [← positiveLoopToLoop_app_apply k H (CommAlgCat.of k R) g]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact positiveLoopPerm_apply g z

section MapValue

variable {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

/-- The map `Gr_G(R) → Gr_G(S)` of a homomorphism `f : R →ₐ[k] S` of commutative `k`-algebras. -/
def loopGrassmannianMapValue (f : R →ₐ[k] S) (z : LoopGrassmannianPoints k H R) :
    LoopGrassmannianPoints k H S :=
  (loopGrassmannian k H).obj.map (CommAlgCat.ofHom f).op.op z

/-- The map of `f` is the restriction map of the sheaf `Gr_G` along `f`. -/
theorem loopGrassmannianMapValue_def (f : R →ₐ[k] S) (z : LoopGrassmannianPoints k H R) :
    loopGrassmannianMapValue f z = (loopGrassmannian k H).obj.map (CommAlgCat.ofHom f).op.op z :=
  (rfl)

/-- The identity of `R` induces the identity. -/
@[simp]
theorem loopGrassmannianMapValue_id (z : LoopGrassmannianPoints k H R) :
    loopGrassmannianMapValue (AlgHom.id k R) z = z := by
  rw [loopGrassmannianMapValue_def, CommAlgCat.ofHom_id, op_id, op_id,
    CategoryTheory.Functor.map_id_apply]

/-- The maps of homomorphisms of `k`-algebras compose. -/
@[simp]
theorem loopGrassmannianMapValue_loopGrassmannianMapValue (f' : S →ₐ[k] T) (f : R →ₐ[k] S)
    (z : LoopGrassmannianPoints k H R) : loopGrassmannianMapValue f'
      (loopGrassmannianMapValue f z) = loopGrassmannianMapValue (f'.comp f) z := by
  rw [loopGrassmannianMapValue_def, loopGrassmannianMapValue_def, loopGrassmannianMapValue_def,
    CommAlgCat.ofHom_comp, op_comp, op_comp, CategoryTheory.Functor.map_comp_apply]

/-- The map `Gr_G(k) → Gr_G(R)` of the structure homomorphism of `R` sends `z` to the constant point
with value `z`. -/
theorem loopGrassmannianMapValue_ofId (z : LoopGrassmannianPoints k H k) :
    loopGrassmannianMapValue (Algebra.ofId k R) z = constPt z (.of k R) := by
  rw [loopGrassmannianMapValue_def, constPt_def]

variable (f : R →ₐ[k] S)

/-- A homomorphism `f` sends the class of a loop `g` to the class of the image of `g`. -/
@[simp]
theorem loopGrassmannianMapValue_loopGrassmannianClass (g : WithConv (H →ₐ[k] R⸨X⸩)) :
    loopGrassmannianMapValue f (loopGrassmannianClass g) =
      loopGrassmannianClass (AlgHom.mapValue (HahnSeries.mapAlgHom f) g) := by
  rw [loopGrassmannianClass_def, loopGrassmannianClass_def]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact loopGrassmannian_map_projection_app k H (CommAlgCat.ofHom f).op.op g

/-- The restriction map of the sheaf `Gr_G` along a morphism `f` of commutative `k`-algebras sends
the class of a loop `g` to the class of the image of `g`. -/
@[simp]
theorem loopGrassmannian_map_loopGrassmannianClass {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (g : WithConv (H →ₐ[k] A⸨X⸩)) :
    (loopGrassmannian k H).obj.map f.op.op (loopGrassmannianClass g) =
      loopGrassmannianClass (AlgHom.mapValue (HahnSeries.mapAlgHom f.hom) g) :=
  (loopGrassmannianMapValue_def f.hom _).symm.trans
    (loopGrassmannianMapValue_loopGrassmannianClass f.hom g)

/-- The base point is natural in the coefficient algebra. -/
@[simp]
theorem loopGrassmannianMapValue_basePoint :
    loopGrassmannianMapValue f (loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k R)))) =
      loopGrassmannianBasePoint k H (op (op (CommAlgCat.of k S))) := by
  rw [loopGrassmannianMapValue_def, loopGrassmannian_map_basePoint]

/-- The action of loops is natural in the coefficient algebra. -/
@[simp]
theorem loopGrassmannianMapValue_smul (g : WithConv (H →ₐ[k] R⸨X⸩))
    (z : LoopGrassmannianPoints k H R) : loopGrassmannianMapValue f (g • z) =
      AlgHom.mapValue (HahnSeries.mapAlgHom f) g • loopGrassmannianMapValue f z := by
  rw [loopGrassmannianMapValue_def, loopGrassmannianMapValue_def]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact loopGrassmannian_map_smul k H (CommAlgCat.ofHom f).op.op g z

/-- **Every point is the class of a loop over a faithfully flat algebra.** For a point `z` of `Gr_G`
over `R` there is a faithfully flat `R`-algebra `S` such that the image of `z` over `S` is the class
of a loop over `S`. -/
theorem exists_faithfullyFlat_loopGrassmannianMapValue_eq_loopGrassmannianClass
    (z : LoopGrassmannianPoints k H R) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (f : R →ₐ[k] S),
      f.toRingHom.FaithfullyFlat ∧
        ∃ g : WithConv (H →ₐ[k] S⸨X⸩), loopGrassmannianMapValue f z = loopGrassmannianClass g := by
  -- By definition of the quotient `z` lifts to loops over finitely many algebras that cover `R`.
  -- They form one loop over the product of these algebras.
  obtain ⟨n, B, f, hff, hlift⟩ := CommAlgCat.mem_fpqcTopology_iff.mp <|
    Presheaf.imageSieve_mem (CommAlgCat.fpqcTopology k) (loopGrassmannianProjection k H) z
  -- A term, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  have hloc (i : Fin n) : ∃ g : WithConv (H →ₐ[k] (B i)⸨X⸩),
      (loopGrassmannian k H).obj.map (f i).op.op z = loopGrassmannianClass g := by
    obtain ⟨t, ht⟩ := hlift i
    exact ⟨t.down, ht.symm.trans (loopGrassmannianClass_def _).symm⟩
  choose l hl using hloc
  let g : WithConv (H →ₐ[k] (∀ i, B i)⸨X⸩) := (loopPiMulEquiv k ℤ fun i ↦ B i).symm l
  have hpi : (AlgHom.pi fun i ↦ (f i).hom).toRingHom = RingHom.pi fun i ↦ (f i).hom.toRingHom :=
    RingHom.ext fun _ ↦ funext fun i ↦ AlgHom.pi_apply _ _ i
  refine ⟨∀ i, B i, inferInstance, inferInstance, AlgHom.pi fun i ↦ (f i).hom, hpi ▸ hff, g, ?_⟩
  -- The projections of the product form a cover, over whose members the two points agree.
  let p (i : Fin n) : CommAlgCat.of k (∀ i, B i) ⟶ B i :=
    CommAlgCat.ofHom (Pi.evalAlgHom k (fun i ↦ B i) i)
  have hid : (RingHom.pi fun i ↦ (p i).hom.toRingHom) = RingHom.id (∀ i, B i) :=
    congrArg AlgHom.toRingHom (AlgHom.pi_evalAlgHom k fun i ↦ B i)
  refine CommAlgCat.eq_of_isSeparated_fpqcTopology_of_forall_map_eq
    ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property).isSeparated p
    (hid ▸ .of_bijective Function.bijective_id) fun i ↦ ?_
  have hg : loopPiMulEquiv k ℤ (fun i ↦ B i) g i = l i :=
    congrFun (MulEquiv.apply_symm_apply _ _) i
  rw [loopPiMulEquiv_apply_eq_mapValue] at hg
  refine Eq.trans ?_ ((loopGrassmannian_map_loopGrassmannianClass (p i) g).trans
    (congrArg _ hg)).symm
  have hfp : CommAlgCat.ofHom (AlgHom.pi fun i ↦ (f i).hom) ≫ p i = f i := by
    ext x
    simp [p]
  rw [loopGrassmannianMapValue_def, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hfp]
  exact hl i

/-- The map of `f` preserves the points of a subfunctor `Z` of `Gr_G`. -/
theorem loopGrassmannianMapValue_mem {Z : Subfunctor (loopGrassmannian k H).obj}
    {z : LoopGrassmannianPoints k H R} (hz : z ∈ Z.obj (op (op (CommAlgCat.of k R)))) :
    loopGrassmannianMapValue f z ∈ Z.obj (op (op (CommAlgCat.of k S))) :=
  loopGrassmannianMapValue_def f z ▸ Z.map _ hz

/-- Membership in an fpqc subsheaf `Z` of `Gr_G` can be tested after a faithfully flat extension. -/
theorem loopGrassmannianMapValue_mem_iff_of_faithfullyFlat
    {Z : Subfunctor (loopGrassmannian k H).obj}
    (hZ : Presieve.IsSheaf (CommAlgCat.fpqcTopology k) Z.toFunctor) {f : R →ₐ[k] S}
    (hf : f.toRingHom.FaithfullyFlat) {z : LoopGrassmannianPoints k H R} :
    loopGrassmannianMapValue f z ∈ Z.obj (op (op (CommAlgCat.of k S))) ↔
      z ∈ Z.obj (op (op (CommAlgCat.of k R))) := by
  rw [loopGrassmannianMapValue_def]
  exact (Z.mem_obj_iff_of_covering_singleton
    ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property) hZ _
    (CommAlgCat.generate_singleton_op_mem_fpqcTopology (CommAlgCat.ofHom f) hf) z).symm

end MapValue

/-- **Inclusions between subfunctors of the loop Grassmannian are tested on classes of loops.** If
the subfunctor `Z'` of `Gr_G` is an fpqc sheaf, then a subfunctor `Z` is contained in `Z'` as soon
as every class of a loop which lies in `Z` lies in `Z'`. -/
theorem le_of_forall_loopGrassmannianClass_mem {Z Z' : Subfunctor (loopGrassmannian k H).obj}
    (hZ' : Presieve.IsSheaf (CommAlgCat.fpqcTopology k) Z'.toFunctor)
    (h : ∀ (S : Type u) [CommRing S] [Algebra k S] (g : WithConv (H →ₐ[k] S⸨X⸩)),
      loopGrassmannianClass g ∈ Z.obj (op (op (.of k S))) →
        loopGrassmannianClass g ∈ Z'.obj (op (op (.of k S)))) : Z ≤ Z' := by
  rintro ⟨⟨A⟩⟩ z hz
  obtain ⟨S, _, _, f, hf, g, hg⟩ :=
    exists_faithfullyFlat_loopGrassmannianMapValue_eq_loopGrassmannianClass (R := A) z
  refine (Subfunctor.mem_obj_iff_of_covering_singleton _
    ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property) hZ' _
    (CommAlgCat.generate_singleton_op_mem_fpqcTopology (CommAlgCat.ofHom f) hf) z).2 ?_
  have hz' := loopGrassmannianMapValue_mem f hz
  rw [hg] at hz'
  exact ((loopGrassmannianMapValue_def f z).symm.trans hg) ▸ h S g hz'

/-! ### Translation by a loop over the base ring -/

/-- Translation by a loop `x` over `k`, as an endomorphism of `Gr_G`. -/
def loopGrassmannianTranslation (x : WithConv (H →ₐ[k] k⸨X⸩)) :
    (loopGrassmannian k H).obj ⟶ (loopGrassmannian k H).obj where
  app A := TypeCat.ofHom fun z : LoopGrassmannianPoints k H A.unop.unop ↦
    extendLoop A.unop.unop x • z
  naturality A B f := by
    ext z
    have h := loopGrassmannianMapValue_smul f.unop.unop.hom (extendLoop A.unop.unop x) z
    rw [mapValue_extendLoop, loopGrassmannianMapValue_def, loopGrassmannianMapValue_def] at h
    -- `exact`, not `rw`: `f` is `(CommAlgCat.ofHom f.unop.unop.hom).op.op`, and the two composites
    -- are evaluated at `z`, by definition.
    exact h.symm

/-- Translation by `x` acts on the points over `A` through the extension of `x` to `A`. -/
@[simp]
theorem loopGrassmannianTranslation_app (x : WithConv (H →ₐ[k] k⸨X⸩))
    (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (z : LoopGrassmannianPoints k H A.unop.unop) :
    dsimp% (loopGrassmannianTranslation x).app A z = extendLoop A.unop.unop x • z :=
  (rfl)

variable (k H) in
/-- Translation by the trivial loop is the identity. -/
@[simp]
theorem loopGrassmannianTranslation_one :
    loopGrassmannianTranslation (1 : WithConv (H →ₐ[k] k⸨X⸩)) = 𝟙 _ := by
  ext A : 2
  refine ConcreteCategory.hom_ext _ _ fun z ↦ (loopGrassmannianTranslation_app 1 A z).trans ?_
  rw [map_one, one_smul, NatTrans.id_app, ConcreteCategory.id_apply]

/-- Translation by `x * y` is translation by `y` followed by translation by `x`. -/
theorem loopGrassmannianTranslation_mul (x y : WithConv (H →ₐ[k] k⸨X⸩)) :
    loopGrassmannianTranslation (x * y) =
      loopGrassmannianTranslation y ≫ loopGrassmannianTranslation x := by
  ext A : 2
  refine ConcreteCategory.hom_ext _ _ fun z ↦
    (loopGrassmannianTranslation_app (x * y) A z).trans ?_
  rw [map_mul, mul_smul, NatTrans.comp_app_apply]
  exact ((loopGrassmannianTranslation_app x A _).trans
    (congrArg _ (loopGrassmannianTranslation_app y A z))).symm

end

end TauCeti.HopfAlgebra

namespace CommHopfAlgCat.Hom

open TauCeti.HopfAlgebra

/-- The map `Gr_G ⟶ Gr_G'` of a homomorphism of affine groups is natural in the coefficient
algebra: it commutes with the maps `Gr(R) → Gr(S)` of a homomorphism `f : R →ₐ[k] S`. -/
@[simp]
theorem loopGrassmannianMap_app_loopGrassmannianMapValue {k : Type u} [CommRing k]
    {H K : CommHopfAlgCat.{v} k} (φ : H ⟶ K) {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (f : R →ₐ[k] S) (z : LoopGrassmannianPoints k K R) :
    φ.loopGrassmannianMap.hom.app (op (op (.of k S))) (loopGrassmannianMapValue f z) =
      loopGrassmannianMapValue f (φ.loopGrassmannianMap.hom.app (op (op (.of k R))) z) := by
  rw [loopGrassmannianMapValue_def, loopGrassmannianMapValue_def]
  exact NatTrans.naturality_apply _ _ _

end CommHopfAlgCat.Hom
