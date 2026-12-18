/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.AlgebraicGeometry.AugmentationPoint.ClosedPoints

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

This is the specialization step in the proof that a maximal torus stays maximal after an
extension of algebraically closed fields.

## Main declarations

* `TauCeti.DiagonalizableGroup.exists_surjective_kerOfSurjective_le_of_baseChange`: the
  specialization of a split diagonalizable closed subgroup from `K` to `k`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1 and Example 3.2.3.
* EGA IV₃, §8: the spreading out of morphisms over a finitely generated subalgebra.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti

namespace DiagonalizableGroup

universe u

section Spreading

variable {k : Type u} {K : Type u} [Field k] [CommRing K] [Algebra k K]

/-- An element of `K[M]` lies in `A[M]` for every subalgebra `A` that contains a given finite set
of coefficients. -/
private theorem exists_finset_mem_range_mapAlgHom {M : Type u} [Monoid M] (x : MonoidAlgebra K M) :
    ∃ t : Finset K, ∀ A : Subalgebra k K, (t : Set K) ⊆ A →
      x ∈ (MonoidAlgebra.mapAlgHom M A.val).range := by
  classical
  refine ⟨x.coeff.support.image x.coeff, fun A hA ↦ ?_⟩
  have hx : x ∈ Set.range (MonoidAlgebra.map (M := M) (A.val : A →+ K)) := by
    rw [MonoidAlgebra.range_map]
    intro m
    by_cases hm : m ∈ x.coeff.support
    · exact ⟨⟨x.coeff m, hA (Finset.mem_image_of_mem _ hm)⟩, rfl⟩
    · exact ⟨0, by simp [Finsupp.notMem_support_iff.mp hm]⟩
  obtain ⟨y, rfl⟩ := hx
  exact (AlgHom.mem_range _).mpr ⟨y, by ext m; simp⟩

/-- An element of `K ⊗[k] N` comes from `A ⊗[k] N` for every subalgebra `A` that contains a given
finite set of scalars. -/
private theorem exists_finset_mem_range_rTensor {N : Type u} [AddCommGroup N] [Module k N]
    (y : K ⊗[k] N) :
    ∃ t : Finset K, ∀ A : Subalgebra k K, (t : Set K) ⊆ A →
      y ∈ LinearMap.range (LinearMap.rTensor N A.val.toLinearMap) := by
  obtain ⟨B, ⟨t, rfl⟩, hy⟩ := TensorProduct.Algebra.exists_of_fg (R := k) y
  refine ⟨t, fun A hA ↦ ?_⟩
  have hBA : Algebra.adjoin k (t : Set K) ≤ A := Algebra.adjoin_le hA
  obtain ⟨z, rfl⟩ := hy
  refine ⟨LinearMap.rTensor N (Subalgebra.inclusion hBA).toLinearMap z, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  rfl

/-- Restricting the coefficients of a monoid algebra to a subalgebra is injective. -/
private theorem mapAlgHom_val_injective {M : Type u} [Monoid M] (A : Subalgebra k K) :
    Function.Injective (MonoidAlgebra.mapAlgHom M A.val) := by
  intro x y hxy
  ext m
  simpa using congrArg (fun z ↦ z.coeff m) hxy

/-- Restricting the coefficients of a monoid algebra to a subalgebra `A` is `A`-linear. -/
private theorem mapAlgHom_val_smul {M : Type u} [Monoid M] (A : Subalgebra k K) (a : A)
    (x : MonoidAlgebra A M) :
    MonoidAlgebra.mapAlgHom M A.val (a • x) = (a : K) • MonoidAlgebra.mapAlgHom M A.val x := by
  ext m
  simp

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
  have hι : Function.Injective ι := mapAlgHom_val_injective A
  let ψK : H →ₐ[k] MonoidAlgebra K G :=
    (AlgHom.liftEquiv k K H _).symm (φ.hom : K ⊗[k] H →ₐ[K] MonoidAlgebra K G)
  have hψK : ψK.range ≤ ι.range := by
    rintro _ ⟨h, rfl⟩
    exact hrange h
  let ψA : H →ₐ[k] MonoidAlgebra A G :=
    (AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (ψK.codRestrict ι.range fun h ↦ hψK ⟨h, rfl⟩)
  have hψA (h : H) : ι (ψA h) = φ.hom (1 ⊗ₜ h) :=
    congrArg Subtype.val ((AlgEquiv.ofInjective ι hι).apply_symm_apply _)
  refine ⟨AlgHom.liftEquiv k A H _ ψA, fun z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a h =>
    rw [AlgHom.liftEquiv_tmul, mapAlgHom_val_smul, hψA, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, Subalgebra.coe_val, ← mul_one (a : K), ← smul_eq_mul,
      ← smul_tmul', map_smul, smul_eq_mul, mul_one]

/-- **Descent to a subalgebra.** A surjection of Hopf algebras `K ⊗[k] H → K[G]` descends to a
surjection of Hopf algebras `A ⊗[k] H → A[G]` over a subalgebra `A` of `K` that contains the
coefficients of the images of `1 ⊗ h`, and over which preimages of monoid generators of `G` are
defined. -/
private theorem exists_descent
    (φ : CommHopfAlgCat.baseChange (K := K) H ⟶ (coordinateRing K G).obj)
    (A : Subalgebra k K)
    (hrange : ∀ h : H, φ.hom (1 ⊗ₜ h) ∈ (MonoidAlgebra.mapAlgHom G A.val).range)
    (S : Set G) (hS : Submonoid.closure S = ⊤)
    (hgen : ∀ g ∈ S, ∃ z : A ⊗[k] H,
      φ.hom (LinearMap.rTensor H A.val.toLinearMap z) = MonoidAlgebra.single g 1) :
    ∃ (φA : CommHopfAlgCat.baseChange (K := A) H ⟶ (coordinateRing A G).obj),
      Function.Surjective φA.hom ∧
      (CommHopfAlgCat.baseChangeTowerIso (E := A) k K H).inv ≫
          CommHopfAlgCat.baseChangeMap (K := K) φA ≫
            (baseChangeCoordinateHopfAlgebraIso A K G).hom = φ := by
  let ι : MonoidAlgebra A G →ₐ[k] MonoidAlgebra K G := MonoidAlgebra.mapAlgHom G A.val
  have hι : Function.Injective ι := mapAlgHom_val_injective A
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
    have hmap : Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A K) (AlgHom.id k H) z =
        LinearMap.rTensor H A.val.toLinearMap z := by
      induction z using TensorProduct.inductionOn with
      | tmul a h => rfl
      | add z z' hz hz' => simp only [map_add, hz, hz']
    rw [hmap, hof]
    exact (hfA z).symm
  have hT : Function.Injective (algebraMap A K) := Subtype.val_injective
  let φA : CommHopfAlgCat.baseChange (K := A) H ⟶ (coordinateRing A G).obj :=
    _root_.CommHopfAlgCat.ofHom (BialgHom.ofBaseChange hT fA F hF)
  refine ⟨φA, ?_, ?_⟩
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
      Algebra.TensorProduct.includeRight_apply, BialgHom.coe_toAlgHom,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
    rw [CommHopfAlgCat.baseChangeTowerIso_inv_apply, CommHopfAlgCat.baseChangeMap_apply_tmul,
      baseChangeCoordinateHopfAlgebraIso_hom_apply, MonoidAlgebra.scalarTensorBialgEquiv_tmul,
      one_smul, hof]
    simpa [φA] using hfA (1 ⊗ₜ h)

/-- A surjection of Hopf algebras `K ⊗[k] H → K[G]` is defined over a finitely generated
subalgebra `A` of `K`: some surjection of Hopf algebras `A ⊗[k] H → A[G]` becomes it after
extension to `K`. -/
private theorem exists_fg_descent [Algebra.FiniteType k H]
    (φ : CommHopfAlgCat.baseChange (K := K) H ⟶ (coordinateRing K G).obj)
    (hφ : Function.Surjective φ.hom) :
    ∃ (A : Subalgebra k K) (_ : A.FG)
      (φA : CommHopfAlgCat.baseChange (K := A) H ⟶ (coordinateRing A G).obj),
      Function.Surjective φA.hom ∧
      (CommHopfAlgCat.baseChangeTowerIso (E := A) k K H).inv ≫
          CommHopfAlgCat.baseChangeMap (K := K) φA ≫
            (baseChangeCoordinateHopfAlgebraIso A K G).hom = φ := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  obtain ⟨S, hS⟩ := Monoid.exists_of_isMulFG G
  choose y hy using fun g : G ↦ hφ (MonoidAlgebra.single g 1)
  choose tψ htψ using fun h : H ↦ exists_finset_mem_range_mapAlgHom (k := k) (φ.hom (1 ⊗ₜ h))
  choose ty hty using fun g : G ↦ exists_finset_mem_range_rTensor (k := k) (y g)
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
  have hgen (g : G) (hg : g ∈ (S : Set G)) : ∃ z : A ⊗[k] H,
      φ.hom (LinearMap.rTensor H A.val.toLinearMap z) = MonoidAlgebra.single g 1 := by
    obtain ⟨z, hz⟩ := hty g A fun x hx ↦ Algebra.subset_adjoin
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨g, hg, hx⟩))
    exact ⟨z, hz ▸ hy g⟩
  obtain ⟨φA, hφA, hbase⟩ := exists_descent φ A hrange S hS hgen
  exact ⟨A, Subalgebra.fg_adjoin_finset _, φA, hφA, hbase⟩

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
  obtain ⟨A, hAfg, φA, hφA, hbase⟩ := exists_fg_descent φ hφ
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
  obtain ⟨χ⟩ := nonempty_algHom_of_isAlgClosed (k := k) (A := A)
  let : Algebra A k := χ.toRingHom.toAlgebra
  have : IsScalarTower k A k := IsScalarTower.of_algebraMap_eq fun x ↦ (χ.commutes x).symm
  let e : CommHopfAlgCat.baseChange (K := k) (CommHopfAlgCat.baseChange (K := A) H) ≅ H :=
    CommHopfAlgCat.baseChangeTowerIso (E := A) k k H ≪≫ H.baseChangeSelfIso
  let t := baseChangeCoordinateHopfAlgebraIso A k G
  let ψ : H ⟶ (coordinateRing k G).obj :=
    e.inv ≫ CommHopfAlgCat.baseChangeMap (K := k) φA ≫ t.hom
  have hψ : Function.Surjective ψ.hom := by
    simp only [ψ, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso t.hom).2.comp
      ((CommHopfAlgCat.baseChangeMap_surjective φA hφA).comp
        (ConcreteCategory.bijective_of_isIso e.inv).2)
  refine ⟨ψ, hψ, ?_⟩
  rw [← CommHopfAlgCat.map_baseChangeHopfIdeal_kerOfSurjective e t hφA hψ rfl]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (HopfIdeal.mem_map_iff_of_surjective
    (ConcreteCategory.bijective_of_isIso e.hom).2).mp hx
  have hy' := CommHopfAlgCat.baseChangeHopfIdeal_mono (K := k) hAle hy
  rw [CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal (E := A) k k I,
    HopfIdeal.mem_comapOfSurjective] at hy'
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective_baseChangeSelfIso_inv I,
    HopfIdeal.mem_comapOfSurjective]
  simpa [e] using hy'

end Spreading

end DiagonalizableGroup

end TauCeti
