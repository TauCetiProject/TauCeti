/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.SplitKernel
public import TauCeti.CategoryTheory.Exact.NilpotentPair
public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.DirectSum
public import TauCeti.CategoryTheory.ObjectProperty.Small

/-!
# The Nil groups of an exact category

Let `E` be an exact structure on an essentially small additive category `C`. The functor
`(x, θ) ↦ x` from the exact category `E.nilpotentPair` of nilpotent pairs to `E` is exact, and has
the exact section `x ↦ (x, 0)`. The **Nil groups** `Nil_n(E)` are the kernels of the induced maps
`K_n(E.nilpotentPair) → K_n(E)`. Since the section splits these maps and the K-groups are
commutative,

`K_n(E.nilpotentPair) ≃ Nil_n(E) × K_n(E)`,

naturally in conflation-exact functors.

In degree zero, a nilpotent pair `(x, θ)` has the class `[(x, θ)] - [(x, 0)]` in `Nil_0(E)`. These
classes are additive on conflations, vanish for `θ = 0`, and generate `Nil_0(E)`.

As for all K-groups in this library, the group law is written multiplicatively. For the finitely
generated projective modules over a ring, the Nil groups are the groups
`TauCeti.AlgebraicNilGroup` of the ring.

## Main definitions

* `TauCeti.ExactStructure.NilGroup`: the group `Nil_n(E)`.
* `TauCeti.ExactStructure.NilGroup.prodEquiv`: the decomposition of `K_n(E.nilpotentPair)`.
* `TauCeti.ExactStructure.NilGroup.map`: the map of Nil groups of a conflation-exact functor.
* `TauCeti.ExactStructure.NilGroup.ofPair`: the class of a nilpotent pair in `Nil_0(E)`.

## Main results

* `TauCeti.ExactStructure.NilGroup.map_id`, `TauCeti.ExactStructure.NilGroup.map_comp`,
  `TauCeti.ExactStructure.NilGroup.map_eq_of_iso`: functoriality.
* `TauCeti.ExactStructure.NilGroup.prodEquiv_map`: naturality of the decomposition.
* `TauCeti.ExactStructure.NilGroup.ofPair_zeroSection`,
  `TauCeti.ExactStructure.NilGroup.ofPair_conflation` and
  `TauCeti.ExactStructure.NilGroup.closure_range_ofPair`: the classes of nilpotent pairs in
  `Nil_0(E)`.

## References

* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter II, §7.4.4 and
  Chapter IV, §6.7.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v v' v'' u u' u''

namespace TauCeti.ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  [EssentiallySmall.{w} D]
  {K : Type u''} [Category.{v''} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]
  [EssentiallySmall.{w} K]

variable (E : ExactStructure C) {E' : ExactStructure D} {E'' : ExactStructure K}

/-- **The Nil groups of an exact category** `Nil_n(E)`, for `n ≥ 0`: the kernel of the map
`K_n(E.nilpotentPair) → K_n(E)` induced by `(x, θ) ↦ x`. -/
abbrev NilGroup (n : ℕ) : Type w :=
  (SmallKGroup.map.{w} E.isConflationExact_nilpotentPairForget n).ker

namespace NilGroup

/-- Forgetting the endomorphism after `x ↦ (x, 0)` induces the identity of the K-groups. -/
@[simp]
theorem map_forget_map_zeroSection (n : ℕ) (x : E.SmallKGroup.{w} n) :
    SmallKGroup.map E.isConflationExact_nilpotentPairForget n
      (SmallKGroup.map E.isConflationExact_nilpotentPairZeroSection n x) = x := by
  rw [← MonoidHom.comp_apply, ← SmallKGroup.map_comp,
    SmallKGroup.map_eq_of_iso _ .id (eqToIso NilpotentPair.zeroSection_comp_forget),
    SmallKGroup.map_id, MonoidHom.id_apply]

/-- **The K-groups of nilpotent pairs split** as `Nil_n(E) × K_n(E)`. -/
def prodEquiv (n : ℕ) :
    E.nilpotentPair.SmallKGroup.{w} n ≃* E.NilGroup.{w} n × E.SmallKGroup.{w} n :=
  (SmallKGroup.map E.isConflationExact_nilpotentPairForget n).mulEquivKerProdOfRightInverse
    (SmallKGroup.map E.isConflationExact_nilpotentPairZeroSection n)
    (map_forget_map_zeroSection E n) fun _ _ ↦ IsMulCommutative.is_comm.comm _ _

/-- The `Nil_n(E)` component of `x` is `x` divided by the image of `x` under `(x, θ) ↦ (x, 0)`. -/
@[simp]
theorem coe_prodEquiv_apply_fst (n : ℕ) (x : E.nilpotentPair.SmallKGroup.{w} n) :
    ((prodEquiv E n x).1 : E.nilpotentPair.SmallKGroup n) =
      x * (SmallKGroup.map E.isConflationExact_nilpotentPairZeroSection n
        (SmallKGroup.map E.isConflationExact_nilpotentPairForget n x))⁻¹ :=
  MonoidHom.coe_mulEquivKerProdOfRightInverse_fst ..

/-- The `K_n(E)` component is the map induced by `(x, θ) ↦ x`. -/
@[simp]
theorem prodEquiv_apply_snd (n : ℕ) (x : E.nilpotentPair.SmallKGroup.{w} n) :
    (prodEquiv E n x).2 = SmallKGroup.map E.isConflationExact_nilpotentPairForget n x :=
  MonoidHom.mulEquivKerProdOfRightInverse_snd ..

/-- The inverse of the decomposition multiplies an element of `Nil_n(E)` by the image of an element
of `K_n(E)` under `x ↦ (x, 0)`. -/
@[simp]
theorem prodEquiv_symm_apply (n : ℕ) (y : E.NilGroup.{w} n × E.SmallKGroup.{w} n) :
    (prodEquiv E n).symm y =
      (y.1 : E.nilpotentPair.SmallKGroup n) *
        SmallKGroup.map E.isConflationExact_nilpotentPairZeroSection n y.2 :=
  MonoidHom.mulEquivKerProdOfRightInverse_symm_apply ..

/-- The decomposition sends an element of `Nil_n(E)` to itself in the first component. -/
@[simp]
theorem prodEquiv_coe (n : ℕ) (y : E.NilGroup.{w} n) :
    prodEquiv E n (y : E.nilpotentPair.SmallKGroup n) = (y, 1) := by
  simp [← MulEquiv.eq_symm_apply]

/-- The decomposition sends the image of an element of `K_n(E)` under `x ↦ (x, 0)` to that element
in the second component. -/
@[simp]
theorem prodEquiv_map_zeroSection (n : ℕ) (x : E.SmallKGroup.{w} n) :
    prodEquiv E n (SmallKGroup.map E.isConflationExact_nilpotentPairZeroSection n x) = (1, x) := by
  simp [← MulEquiv.eq_symm_apply]

/-! ### Conflation-exact functors -/

section Map

variable {E} {F G : C ⥤ D} {H : D ⥤ K} [F.Additive] [G.Additive] [H.Additive]

/-- The maps of K-groups induced by `F` commute with those forgetting the endomorphism. -/
theorem map_forget_map_nilpotentPairMap (hF : E.IsConflationExact E' F) (n : ℕ)
    (x : E.nilpotentPair.SmallKGroup.{w} n) :
    SmallKGroup.map E'.isConflationExact_nilpotentPairForget n
        (SmallKGroup.map hF.nilpotentPairMap n x) =
      SmallKGroup.map hF n (SmallKGroup.map E.isConflationExact_nilpotentPairForget n x) :=
  DFunLike.congr_fun (SmallKGroup.map_square hF.nilpotentPairMap
    E'.isConflationExact_nilpotentPairForget E.isConflationExact_nilpotentPairForget hF
    (eqToIso (NilpotentPair.map_comp_forget F)) n) x

/-- The maps of K-groups induced by `F` commute with those of the functors `x ↦ (x, 0)`. -/
theorem map_nilpotentPairMap_map_zeroSection (hF : E.IsConflationExact E' F) (n : ℕ)
    (x : E.SmallKGroup.{w} n) :
    SmallKGroup.map hF.nilpotentPairMap n
        (SmallKGroup.map E.isConflationExact_nilpotentPairZeroSection n x) =
      SmallKGroup.map E'.isConflationExact_nilpotentPairZeroSection n (SmallKGroup.map hF n x) :=
  DFunLike.congr_fun (SmallKGroup.map_square E.isConflationExact_nilpotentPairZeroSection
    hF.nilpotentPairMap hF E'.isConflationExact_nilpotentPairZeroSection
    (NilpotentPair.zeroSectionCompMapIso F) n) x

/-- **The map of Nil groups of a conflation-exact functor**, the restriction of the map of K-groups
of nilpotent pairs. -/
def map (hF : E.IsConflationExact E' F) (n : ℕ) : E.NilGroup.{w} n →* E'.NilGroup.{w} n :=
  ((SmallKGroup.map hF.nilpotentPairMap n).comp (Subgroup.subtype _)).codRestrict _ fun x ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_forget_map_nilpotentPairMap hF,
      Subgroup.subtype_apply, MonoidHom.mem_ker.1 x.property, map_one]

/-- The map of Nil groups is the restriction of the map of K-groups of nilpotent pairs. -/
@[simp]
theorem coe_map (hF : E.IsConflationExact E' F) (n : ℕ) (x : E.NilGroup.{w} n) :
    (map hF n x : E'.nilpotentPair.SmallKGroup n) = SmallKGroup.map hF.nilpotentPairMap n x :=
  (rfl)

variable (E) in
/-- The identity functor induces the identity of the Nil groups. -/
@[simp]
theorem map_id (n : ℕ) :
    map (IsConflationExact.id (E := E)) n = MonoidHom.id (E.NilGroup.{w} n) := by
  ext x
  rw [coe_map, SmallKGroup.map_eq_of_iso _ .id (NilpotentPair.mapId C), SmallKGroup.map_id]
  simp

/-- **Functoriality.** A composite of conflation-exact functors induces the composite of the maps
of Nil groups. -/
theorem map_comp (hF : E.IsConflationExact E' F) (hH : E'.IsConflationExact E'' H) (n : ℕ) :
    map.{w} (hF.comp hH) n = (map hH n).comp (map hF n) := by
  ext x
  rw [coe_map, SmallKGroup.map_eq_of_iso _ (hF.nilpotentPairMap.comp hH.nilpotentPairMap)
    (NilpotentPair.mapComp F H),
    SmallKGroup.map_comp hF.nilpotentPairMap hH.nilpotentPairMap]
  simp

/-- **Isomorphic conflation-exact functors induce the same map of Nil groups.** -/
theorem map_eq_of_iso (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) (α : F ≅ G)
    (n : ℕ) : map.{w} hF n = map hG n := by
  ext x
  rw [coe_map, coe_map, SmallKGroup.map_eq_of_iso _ hG.nilpotentPairMap (NilpotentPair.mapIso α)]

/-- **Naturality of the decomposition** `K_n(E.nilpotentPair) ≃ Nil_n(E) × K_n(E)`. -/
@[simp]
theorem prodEquiv_map (hF : E.IsConflationExact E' F) (n : ℕ)
    (x : E.nilpotentPair.SmallKGroup.{w} n) :
    prodEquiv E' n (SmallKGroup.map hF.nilpotentPairMap n x) =
      (map hF n).prodMap (SmallKGroup.map hF n) (prodEquiv E n x) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [MonoidHom.coe_prodMap, Prod.map_fst, coe_map, coe_prodEquiv_apply_fst,
      coe_prodEquiv_apply_fst, map_mul, map_inv, map_forget_map_nilpotentPairMap hF,
      map_nilpotentPairMap_map_zeroSection hF]
  · rw [MonoidHom.coe_prodMap, Prod.map_snd, prodEquiv_apply_snd, prodEquiv_apply_snd,
      map_forget_map_nilpotentPairMap hF]

end Map

/-- **The Nil groups of a zero exact category vanish.** -/
theorem subsingleton_of_isZero (h : ∀ X : C, IsZero X) (n : ℕ) :
    Subsingleton (E.NilGroup.{w} n) :=
  have := E.nilpotentPair.subsingleton_smallKGroup.{w}
    (fun A ↦ (IsZero.iff_id_eq_zero A).2
    ((NilpotentPair.forget C).map_injective ((h _).eq_of_src _ _))) n
  inferInstance

/-! ### Degree zero -/

section KZero

/-- **The class of a nilpotent pair** `(x, θ)` in `Nil_0(E)`, which is `[(x, θ)] - [(x, 0)]` in the
Grothendieck group of nilpotent pairs. -/
def ofPair (A : NilpotentPair C) : E.NilGroup.{w} 0 :=
  (prodEquiv E 0 (SmallKGroup.exactK0MulEquiv _ (.ofAdd (.of A)))).1

/-- In the K-groups of nilpotent pairs, the class of `(x, θ)` is `[(x, θ)] - [(x, 0)]`. -/
theorem coe_ofPair (A : NilpotentPair C) :
    (ofPair.{w} E A : E.nilpotentPair.SmallKGroup 0) =
      SmallKGroup.exactK0MulEquiv E.nilpotentPair (.ofAdd
        (ExactK0.of A - ExactK0.of ((NilpotentPair.zeroSection C).obj A.obj.a))) := by
  simp [ofPair, sub_eq_add_neg]

/-- **The class of `(x, 0)` is trivial.** -/
@[simp]
theorem ofPair_zeroSection (x : C) :
    ofPair.{w} E ((NilpotentPair.zeroSection C).obj x) = 1 := by
  ext
  rw [coe_ofPair, NilpotentPair.zeroSection_obj_obj_a, sub_self, ofAdd_zero, map_one,
    OneMemClass.coe_one]

/-- **The class in `Nil_0(E)` is additive on conflations** of nilpotent pairs. -/
theorem ofPair_conflation {S : ShortComplex (NilpotentPair C)} (hS : E.nilpotentPair.Conflation S) :
    ofPair.{w} E S.X₂ = ofPair E S.X₁ * ofPair E S.X₃ := by
  simp only [ofPair, ExactK0.of_conflation hS, ofAdd_add, map_mul, Prod.fst_mul]

/-- **The classes of nilpotent pairs generate `Nil_0(E)`.** -/
theorem closure_range_ofPair :
    Subgroup.closure (Set.range (ofPair.{w} E)) = ⊤ := by
  have h (x : ExactK0.{w} E.nilpotentPair) :
      (prodEquiv E 0 (SmallKGroup.exactK0MulEquiv _ (.ofAdd x))).1 ∈
        Subgroup.closure (Set.range (ofPair.{w} E)) := by
    induction x using ExactK0.induction_on with
    | zero => simp
    | of A => exact Subgroup.subset_closure ⟨A, by rw [ofPair]⟩
    | add a b ha hb => simpa only [ofAdd_add, map_mul, Prod.fst_mul] using mul_mem ha hb
    | neg a ha => simpa only [ofAdd_neg, map_inv, Prod.fst_inv] using inv_mem ha
  refine (Subgroup.eq_top_iff' _).2 fun y ↦ ?_
  -- `y` is the first component of the class of some element of the Grothendieck group.
  obtain ⟨x, hx⟩ := ((SmallKGroup.exactK0MulEquiv _).trans (prodEquiv E 0)).surjective (y, 1)
  simpa only [← MulEquiv.trans_apply, ofAdd_toAdd, hx] using h x.toAdd

/-- The map of Nil groups of `F` sends the class of `(x, θ)` to that of `(F x, F θ)`. -/
@[simp]
theorem map_ofPair {E} {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    (A : NilpotentPair C) :
    map.{w} hF 0 (ofPair E A) = ofPair E' ((NilpotentPair.map F).obj A) := by
  have h := congrArg Prod.fst (prodEquiv_map hF 0
    (SmallKGroup.exactK0MulEquiv _ (.ofAdd (.of A))))
  rw [SmallKGroup.map_exactK0MulEquiv, ExactK0.map_of] at h
  rw [ofPair, ofPair, h, MonoidHom.coe_prodMap, Prod.map_fst]

end KZero

end NilGroup

end TauCeti.ExactStructure
