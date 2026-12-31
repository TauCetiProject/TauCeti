/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.MonoidAlgebra.SubalgebraCoefficients
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Specializing split diagonalizable subgroups to an algebraically closed field

Let `H` be the coordinate Hopf algebra of an affine group of finite type over an algebraically
closed field `k`, and let `K` be a nonzero commutative `k`-algebra. A surjection of Hopf algebras
`K ⊗[k] H → K[M]`, for a finitely generated commutative group `M`, is a closed immersion of the
split diagonalizable group `D(M)` into the base change of the group to `K`. This file shows that
such a closed immersion can be specialized to one over `k`: there is a surjection of Hopf algebras
`H → k[M]`, and if the subgroup cut out over `K` contains the base change of a closed subgroup
`I` of the group over `k`, then the specialized subgroup contains `I`.

The proof spreads out: the surjection and the data witnessing its surjectivity are defined over
a finitely generated `k`-subalgebra `A` of `K`. Over `A` it is still a morphism of Hopf algebras,
because `A → K` is injective and `A[M]` is free (`BialgHom.ofBaseChange`). By the weak
Nullstellensatz, `A` has a `k`-point `A → k`, and base change along it gives the surjection over
`k`. The containment of subgroups passes through the same two steps.

The specialization of a morphism `D(G)_A → (Spec H)_A` along a `k`-point of `A` is defined for each
commutative ring `k` and each commutative `k`-algebra `A` (`specialization`).

This is the specialization step in the proof that a maximal torus stays maximal after an
extension of algebraically closed fields.

## Main declarations

* `TauCeti.DiagonalizableGroup.specialization`: the specialization of a morphism
  `D(G)_A → (Spec H)_A` along a `k`-point of `A`, with its coefficients
  (`specialization_hom_apply`). It preserves closed immersions (`specialization_hom_surjective`).
* `TauCeti.DiagonalizableGroup.exists_fg_subalgebra_descent`: a homomorphism from a split
  diagonalizable group over `K` to a group of finite type is defined over a finitely generated
  `k`-subalgebra of `K`, as a closed immersion if it is one over `K`.
* `TauCeti.DiagonalizableGroup.exists_surjective_kerOfSurjective_le_of_baseChange`: the
  specialization of a split diagonalizable closed subgroup from `K` to `k`.
* `TauCeti.DiagonalizableGroup.nonempty_iso_of_baseChange`: an affine group over `k` which
  becomes isomorphic to `D(G)` over `K` is isomorphic to `D(G)` over `k`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1 and Example 3.2.3.
* EGA IV₃, §8: the spreading out of morphisms over a finitely generated subalgebra.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti

namespace DiagonalizableGroup

universe u

section Specialization

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {H : _root_.CommHopfAlgCat.{u} k} {G : FGCommGrpCat.{u}}

/-- The **specialization** of a morphism `D(G)_A → (Spec H)_A` along a `k`-point `χ` of `A`. It is
the base change of the morphism along `χ`, read as a morphism `D(G) → Spec H` over `k`. -/
noncomputable def specialization (χ : A →ₐ[k] k)
    (φA : CommHopfAlgCat.baseChange (K := A) H ⟶ (coordinateRing A G).obj) :
    H ⟶ (coordinateRing k G).obj :=
  letI : Algebra A k := χ.toRingHom.toAlgebra
  haveI : IsScalarTower k A k := .of_algebraMap_eq' χ.comp_algebraMap.symm
  (CommHopfAlgCat.baseChangeTowerIso (E := A) k k H ≪≫ H.baseChangeSelfIso).inv ≫
    CommHopfAlgCat.baseChangeMap (K := k) φA ≫ (baseChangeCoordinateHopfAlgebraIso A k G).hom

/-- The coefficients of the specialization along `χ` are the images under `χ` of the coefficients
of the morphism over `A`. -/
@[simp]
theorem specialization_hom_apply (χ : A →ₐ[k] k)
    (φA : CommHopfAlgCat.baseChange (K := A) H ⟶ (coordinateRing A G).obj) (h : H) :
    (specialization χ φA).hom h = MonoidAlgebra.mapAlgHom G χ (φA.hom (1 ⊗ₜ h)) := by
  let : Algebra A k := χ.toRingHom.toAlgebra
  have : IsScalarTower k A k := .of_algebraMap_eq' χ.comp_algebraMap.symm
  -- The structure map of the algebra structure given by `χ` is `χ`.
  have hχ : IsScalarTower.toAlgHom k A k = χ := AlgHom.ext fun _ ↦ rfl
  have := baseChangeTowerIso_inv_comp_baseChangeMap_comp_hom_one_tmul (K := k) φA h
  rw [hχ] at this
  rw [← this, ← CommHopfAlgCat.baseChangeSelfIso_inv_apply, ← BialgHom.comp_apply,
    ← _root_.CommHopfAlgCat.hom_comp, specialization, Iso.trans_inv, Category.assoc]

/-- The specialization of a closed immersion `D(G)_A → (Spec H)_A` is a closed immersion. -/
theorem specialization_hom_surjective (χ : A →ₐ[k] k)
    {φA : CommHopfAlgCat.baseChange (K := A) H ⟶ (coordinateRing A G).obj}
    (hφA : Function.Surjective φA.hom) : Function.Surjective (specialization χ φA).hom := by
  let : Algebra A k := χ.toRingHom.toAlgebra
  have : IsScalarTower k A k := .of_algebraMap_eq' χ.comp_algebraMap.symm
  simp only [specialization, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso _).2.comp
    ((CommHopfAlgCat.baseChangeMap_surjective φA hφA).comp
      (ConcreteCategory.bijective_of_isIso _).2)

end Specialization

section Spreading

variable {k : Type u} {K : Type u} [Field k] [CommRing K] [Algebra k K]

variable {H : _root_.CommHopfAlgCat.{u} k} {G : FGCommGrpCat.{u}}

/-- **Descent of the algebra map.** If the images of `1 ⊗ h` under an algebra map
`K ⊗[k] H → K[G]` have coefficients in a subalgebra `A` of `K`, then the map is the extension of
an algebra map `A ⊗[k] H → A[G]`. -/
private theorem exists_algHom_descent
    (φ : CommHopfAlgCat.baseChange (K := K) H ⟶ (coordinateRing K G).obj)
    (A : Subalgebra k K)
    (hrange : ∀ h : H, φ.hom (1 ⊗ₜ h) ∈ (MonoidAlgebra.mapAlgHom G A.val).range) :
    ∃ fA : A ⊗[k] H →ₐ[A] MonoidAlgebra A G, ∀ z : A ⊗[k] H,
      MonoidAlgebra.mapAlgHom G A.val (fA z) = φ.hom (LinearMap.rTensor H A.val.toLinearMap z) := by
  let ι : MonoidAlgebra A G →ₐ[k] MonoidAlgebra K G := MonoidAlgebra.mapAlgHom G A.val
  have hι : Function.Injective ι :=
    MonoidAlgebra.map_injective (M := G) (A.val : A →+ K) Subtype.val_injective
  let ψK : H →ₐ[k] MonoidAlgebra K G :=
    (AlgHom.liftEquiv k K H _).symm (φ.hom : K ⊗[k] H →ₐ[K] MonoidAlgebra K G)
  have hψK : ψK.range ≤ ι.range := by
    rintro _ ⟨h, rfl⟩
    exact hrange h
  let ψA : H →ₐ[k] MonoidAlgebra A G :=
    (AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (ψK.codRestrict ι.range fun h ↦ hψK ⟨h, rfl⟩)
  have hψA (h : H) : ι (ψA h) = φ.hom (1 ⊗ₜ h) := by
    rw [← AlgEquiv.ofInjective_apply ι hι]
    simp only [ψA, ψK, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      AlgEquiv.apply_symm_apply, AlgHom.coe_codRestrict, AlgHom.liftEquiv_symm_apply,
      BialgHom.coe_toAlgHom]
  refine ⟨AlgHom.liftEquiv k A H _ ψA, fun z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a h =>
    rw [AlgHom.liftEquiv_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      Subalgebra.coe_val, TensorProduct.tmul_eq_smul_one_tmul, map_smul φ.hom, ← hψA]
    ext m
    simp [ι]

/-- **Descent to a subalgebra.** A morphism of Hopf algebras `K ⊗[k] H → K[G]` descends to a
morphism of Hopf algebras `A ⊗[k] H → A[G]` over a subalgebra `A` of `K` that contains the
coefficients of the images of `1 ⊗ h`. The descended morphism is surjective if preimages of monoid
generators of `G` are defined over `A`. -/
private theorem exists_descent
    (φ : CommHopfAlgCat.baseChange (K := K) H ⟶ (coordinateRing K G).obj)
    (A : Subalgebra k K)
    (hrange : ∀ h : H, φ.hom (1 ⊗ₜ h) ∈ (MonoidAlgebra.mapAlgHom G A.val).range)
    (S : Set G) (hS : Submonoid.closure S = ⊤) :
    ∃ (φA : CommHopfAlgCat.baseChange (K := A) H ⟶ (coordinateRing A G).obj),
      ((∀ g ∈ S, ∃ z : A ⊗[k] H,
        φ.hom (LinearMap.rTensor H A.val.toLinearMap z) = MonoidAlgebra.single g 1) →
          Function.Surjective φA.hom) ∧
      (CommHopfAlgCat.baseChangeTowerIso (E := A) k K H).inv ≫
          CommHopfAlgCat.baseChangeMap (K := K) φA ≫
            (baseChangeCoordinateHopfAlgebraIso A K G).hom = φ := by
  let ι : MonoidAlgebra A G →ₐ[k] MonoidAlgebra K G := MonoidAlgebra.mapAlgHom G A.val
  have hι : Function.Injective ι :=
    MonoidAlgebra.map_injective (M := G) (A.val : A →+ K) Subtype.val_injective
  obtain ⟨fA, hfA⟩ := exists_algHom_descent φ A hrange
  have hof (x : MonoidAlgebra A G) : MonoidAlgebra.mapAlgHom G (Algebra.ofId A K) x = ι x := by
    ext m
    simp [ι]
  -- Over `K`, the descended map is `φ`, read through the tower and coordinate comparisons.
  let F : K ⊗[A] (A ⊗[k] H) →ₐc[K] K ⊗[A] MonoidAlgebra A G :=
    (MonoidAlgebra.scalarTensorBialgEquiv A K (G := G)).symm.toBialgHom.comp
      (φ.hom.comp (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k A H K).toBialgHom)
  have hF (z : A ⊗[k] H) : F (1 ⊗ₜ z) = 1 ⊗ₜ fA z := by
    apply EquivLike.injective (MonoidAlgebra.scalarTensorBialgEquiv A K (G := G))
    simp only [F, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, BialgEquiv.apply_symm_apply,
      TensorProduct.baseChangeTowerBialgEquiv_one_tmul, MonoidAlgebra.scalarTensorBialgEquiv_tmul,
      one_smul]
    -- The scalar tower algebra map for a subalgebra is its inclusion.
    have hmap : Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A K) (AlgHom.id k H) z =
        LinearMap.rTensor H A.val.toLinearMap z :=
      (AlgHom.rTensor_toLinearMap_apply H A.val z).symm
    rw [hmap, hof]
    exact (hfA z).symm
  have hT : Function.Injective (algebraMap A K) := Subtype.val_injective
  let φA : CommHopfAlgCat.baseChange (K := A) H ⟶ (coordinateRing A G).obj :=
    _root_.CommHopfAlgCat.ofHom (BialgHom.ofBaseChange hT fA F hF)
  refine ⟨φA, fun hgen ↦ ?_, ?_⟩
  · -- The image contains the basis elements of monoid generators of `G`, which generate `A[G]`.
    have hS' : Set.range (fun g : S ↦ MonoidAlgebra.of A G g) ⊆ fA.range := by
      rintro _ ⟨⟨g, hg⟩, rfl⟩
      obtain ⟨z, hz⟩ := hgen g hg
      exact (AlgHom.mem_range _).mpr ⟨z, hι (by simp only [ι, hfA, hz]; simp)⟩
    intro x
    obtain ⟨p, rfl⟩ := MonoidAlgebra.mvPolynomial_aeval_of_surjective_of_closure (R := A) hS x
    have hp := Algebra.adjoin_le hS'
      ((Algebra.adjoin_range_eq_range_aeval A _).ge ⟨p, rfl⟩)
    obtain ⟨z, hz⟩ := (AlgHom.mem_range _).mp hp
    exact ⟨z, by simpa [φA] using hz⟩
  · apply _root_.CommHopfAlgCat.hom_ext
    apply BialgHom.coe_toAlgHom_injective
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun h ↦ ?_)
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, BialgHom.coe_toAlgHom]
    have hval : IsScalarTower.toAlgHom k A K = A.val := AlgHom.ext A.algebraMap_apply
    rw [baseChangeTowerIso_inv_comp_baseChangeMap_comp_hom_one_tmul, hval]
    simpa [φA] using hfA (1 ⊗ₜ h)

/-- Let `H` be of finite type over the field `k`, and let `G` be a finitely generated commutative
group. A morphism of Hopf algebras `K ⊗[k] H → K[G]` is defined over a finitely generated
subalgebra `A` of `K`: some morphism of Hopf algebras `A ⊗[k] H → A[G]` becomes it after extension
to `K`. If the morphism over `K` is surjective, then so is the one over `A`. -/
theorem exists_fg_subalgebra_descent [Algebra.FiniteType k H]
    (φ : CommHopfAlgCat.baseChange (K := K) H ⟶ (coordinateRing K G).obj) :
    ∃ (A : Subalgebra k K) (_ : A.FG)
      (φA : CommHopfAlgCat.baseChange (K := A) H ⟶ (coordinateRing A G).obj),
      (Function.Surjective φ.hom → Function.Surjective φA.hom) ∧
      (CommHopfAlgCat.baseChangeTowerIso (E := A) k K H).inv ≫
          CommHopfAlgCat.baseChangeMap (K := K) φA ≫
            (baseChangeCoordinateHopfAlgebraIso A K G).hom = φ := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  obtain ⟨S, hS⟩ := Monoid.exists_of_isMulFG G
  -- If `φ` is surjective, then `y g` is a preimage of the basis element `g`.
  let y (g : G) : K ⊗[k] H := Function.invFun φ.hom (MonoidAlgebra.single g 1)
  choose tψ htψ using fun h : H ↦
    MonoidAlgebra.exists_finset_mem_range_mapAlgHom (R := k) (φ.hom (1 ⊗ₜ h))
  choose ty hty using fun g : G ↦
    TensorProduct.Algebra.exists_finset_mem_range_rTensor (R := k) (y g)
  -- `A` is generated by the coefficients of the images of generators of `H`, and by the scalars
  -- of preimages of monoid generators of `G`.
  let A : Subalgebra k K := Algebra.adjoin k ((s.biUnion tψ ∪ S.biUnion ty : Finset K) : Set K)
  have hrange (h : H) : φ.hom (1 ⊗ₜ h) ∈ (MonoidAlgebra.mapAlgHom G A.val).range := by
    let ψK : H →ₐ[k] MonoidAlgebra K G :=
      (AlgHom.liftEquiv k K H _).symm (φ.hom : K ⊗[k] H →ₐ[K] MonoidAlgebra K G)
    have hle : Subalgebra.map ψK (Algebra.adjoin k (s : Set H)) ≤
        (MonoidAlgebra.mapAlgHom G A.val).range := by
      rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨h, hh, rfl⟩
      refine htψ h A fun x hx ↦ Algebra.subset_adjoin ?_
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨h, hh, hx⟩)
    rw [hs] at hle
    exact hle ⟨h, Algebra.mem_top, rfl⟩
  have hgen (hφ : Function.Surjective φ.hom) (g : G) (hg : g ∈ (S : Set G)) : ∃ z : A ⊗[k] H,
      φ.hom (LinearMap.rTensor H A.val.toLinearMap z) = MonoidAlgebra.single g 1 := by
    obtain ⟨z, hz⟩ := hty g A fun x hx ↦ Algebra.subset_adjoin
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg, hx⟩))
    exact ⟨z, hz ▸ Function.invFun_eq (hφ _)⟩
  obtain ⟨φA, hφA, hbase⟩ := exists_descent φ A hrange S hS
  exact ⟨A, Subalgebra.fg_adjoin_finset _, φA, fun hφ ↦ hφA (hgen hφ), hbase⟩

/-- **Specialization of split diagonalizable subgroups.** Let `k` be algebraically closed, `H` the
coordinate Hopf algebra of an affine group of finite type over `k`, `I` a Hopf ideal of `H` and `K`
a nonzero commutative `k`-algebra. If a surjection of Hopf algebras `K ⊗[k] H → K[G]` has kernel
contained in the base change of `I`, then some surjection of Hopf algebras `H → k[G]` has kernel
contained in `I`.

Contravariantly: if the split diagonalizable group `D(G)` embeds over `K` as a closed subgroup
containing the base change of the closed subgroup cut out by `I`, then it embeds over `k` as a
closed subgroup containing that subgroup. -/
theorem exists_surjective_kerOfSurjective_le_of_baseChange [IsAlgClosed k] [Nontrivial K]
    [Algebra.FiniteType k H] (I : HopfIdeal k H)
    (φ : CommHopfAlgCat.baseChange (K := K) H ⟶ (coordinateRing K G).obj)
    (hφ : Function.Surjective φ.hom)
    (hle : HopfIdeal.kerOfSurjective φ.hom hφ ≤ CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) :
    ∃ (ψ : H ⟶ (coordinateRing k G).obj) (hψ : Function.Surjective ψ.hom),
      HopfIdeal.kerOfSurjective ψ.hom hψ ≤ I := by
  obtain ⟨A, hAfg, φA, hsurj, hbase⟩ := exists_fg_subalgebra_descent φ
  have hφA := hsurj hφ
  -- Over `A`, the kernel of the descended surjection lies in the base change of `I`.
  have hKle : CommHopfAlgCat.baseChangeHopfIdeal (K := K) (HopfIdeal.kerOfSurjective φA.hom hφA) ≤
      CommHopfAlgCat.baseChangeHopfIdeal (K := K)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := A) I) := by
    intro x hx
    rw [CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal (E := A) k K I,
      HopfIdeal.mem_comapOfSurjective]
    apply hle
    rw [← CommHopfAlgCat.map_baseChangeHopfIdeal_kerOfSurjective
      (CommHopfAlgCat.baseChangeTowerIso (E := A) k K H) (baseChangeCoordinateHopfAlgebraIso A K G)
      hφA hφ hbase]
    exact HopfIdeal.mem_map_of_mem _ hx
  have : Module.Flat A (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := A) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := A) I)) :=
    Module.Flat.of_linearEquiv
      (_root_.CommHopfAlgCat.ofIso (CommHopfAlgCat.quotientBaseChangeIso (K := A) I)).toLinearEquiv
  have hAle := (CommHopfAlgCat.baseChangeHopfIdeal_le_iff (K := K) Subtype.val_injective).mp hKle
  -- Specialize along a `k`-point of `A`, which exists by the weak Nullstellensatz.
  have : Algebra.FiniteType k A := A.fg_iff_finiteType.mp hAfg
  obtain ⟨χ⟩ := nonempty_algHom (k := k) (K := k) (A := A)
  let : Algebra A k := χ.toRingHom.toAlgebra
  have : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq fun x ↦ (χ.commutes x).symm
  let e : CommHopfAlgCat.baseChange (K := k) (CommHopfAlgCat.baseChange (K := A) H) ≅ H :=
    CommHopfAlgCat.baseChangeTowerIso (E := A) k k H ≪≫ H.baseChangeSelfIso
  let t := baseChangeCoordinateHopfAlgebraIso A k G
  have hψ := specialization_hom_surjective χ hφA
  refine ⟨specialization χ φA, hψ, ?_⟩
  -- By definition, `specialization χ φA` is the composite of `e.inv`, the base change of `φA` along
  -- the algebra structure given by `χ`, and `t.hom`.
  rw [← CommHopfAlgCat.map_baseChangeHopfIdeal_kerOfSurjective e t hφA hψ (by
    rw [specialization])]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (HopfIdeal.mem_map_iff_of_surjective
    (ConcreteCategory.bijective_of_isIso e.hom).2).mp hx
  have hy' := CommHopfAlgCat.baseChangeHopfIdeal_mono (K := k) hAle hy
  rw [CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal (E := A) k k I,
    HopfIdeal.mem_comapOfSurjective] at hy'
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective_baseChangeSelfIso_inv I,
    HopfIdeal.mem_comapOfSurjective]
  -- `e` is the tower isomorphism followed by `baseChangeSelfIso`, which the goal undoes.
  have he : e.hom ≫ H.baseChangeSelfIso.inv =
      (CommHopfAlgCat.baseChangeTowerIso (E := A) k k H).hom := by
    simp only [e, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rwa [← he, CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at hy'

/-- **Split diagonalizable groups descend to an algebraically closed field.** Let `k` be
algebraically closed, `H` the coordinate Hopf algebra of an affine group over `k` and `K` a nonzero
commutative `k`-algebra. If `K ⊗[k] H` is isomorphic to `K[G]`, then `H` is isomorphic to `k[G]`. -/
theorem nonempty_iso_of_baseChange [IsAlgClosed k] [Nontrivial K]
    (i : CommHopfAlgCat.baseChange (K := K) H ≅ (coordinateRing K G).obj) :
    Nonempty (H ≅ (coordinateRing k G).obj) := by
  -- `K[G]` is of finite type over `K`, and this descends to `H` along the faithfully flat `k → K`.
  have : Algebra.FiniteType K (K ⊗[k] H) :=
    .equiv ((finiteTypeCommHopfAlgProperty_iff _).mp (coordinateRing K G).property)
      (_root_.CommHopfAlgCat.ofIso i.symm).toAlgEquiv
  have : Algebra.FiniteType k H := .of_finiteType_tensorProduct_of_faithfullyFlat K
  have hi := ConcreteCategory.bijective_of_isIso i.hom
  obtain ⟨ψ, hψ, hker⟩ := exists_surjective_kerOfSurjective_le_of_baseChange ⊥ i.hom hi.2
    (((HopfIdeal.kerOfSurjective_eq_bot_iff _ hi.2).mpr hi.1).trans_le bot_le)
  have : IsIso ψ := (ConcreteCategory.isIso_iff_bijective ψ).mpr
    ⟨(HopfIdeal.kerOfSurjective_eq_bot_iff _ hψ).mp (le_bot_iff.mp hker), hψ⟩
  exact ⟨asIso ψ⟩

end Spreading

end DiagonalizableGroup

end TauCeti
