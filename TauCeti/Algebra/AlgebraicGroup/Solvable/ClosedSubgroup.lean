/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Restriction
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.NoCharacters
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Solvable.UnipotentRadical.Basic
import TauCeti.Algebra.Lie.Basic

/-!
# Connected solvable closed subgroups and their diagonalizable subgroups

Let `B` be a closed subgroup of an affine group `G` over an algebraically closed field, and let `T`
be a maximal torus of `G` contained in `B`. Then `T` is a maximal torus of `B`. When `B` is
smooth, connected and solvable, `B` is the semidirect product of its
unipotent radical `N` and `T`. This file records what this says about the Lie algebras of `N`, `T`
and `B` inside `Lie G`: `Lie B` is spanned by `Lie N` and `Lie T`. These two meet trivially by
`TauCeti.HopfIdeal.disjoint_lieSubalgebra_unipotentRadical`, so the sum is direct.

Let now `D` be a diagonalizable closed subgroup of `B`. A rational point of `B` that
normalizes `D` centralizes it: every function on `D` extends to a class function on `B`, because `B`
modulo its unipotent radical is commutative. Applied over an algebraic closure, this shows that over
any field a rational point of a smooth connected solvable closed subgroup `B` centralizes each
closed subgroup of `B` of multiplicative type that it normalizes, in particular each torus.

## Main declarations

* `TauCeti.HopfIdeal.IsMaximalTorus.lieSubalgebra_unipotentRadicalDefiningIdeal_sup_eq_top`:
  `Lie N + Lie T = Lie G` when `G` itself is smooth, connected and solvable.
* `TauCeti.HopfIdeal.IsMaximalTorus.lieSubalgebra_unipotentRadical_sup_eq_lieSubalgebra`:
  `Lie N + Lie T = Lie B`.
* `TauCeti.HopfIdeal.unipotentRadical_le_of_smoothUnipotent`: `N` contains every smooth unipotent
  closed subgroup of `B`.
* `BialgHom.mem_centralizerPointsSubgroup_of_conjugate_eq_self_of_mem_quotientPointsSubgroup`:
  `N_B(D) = Z_B(D)` on rational points.
* `TauCeti.HopfIdeal.conjugate_eq_self_iff_mem_centralizerPoints_of_multiplicativeType`: over any
  field, a rational point of a smooth connected solvable closed subgroup `B` normalizes a closed
  subgroup of `B` of multiplicative type exactly when it centralizes it.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d), p. 336.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 10.6.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

namespace HopfIdeal

open FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {B J : HopfIdeal k G}

/-- **The Lie algebra of a smooth connected solvable group is spanned by those of its unipotent
radical and of a maximal torus.** -/
theorem IsMaximalTorus.lieSubalgebra_unipotentRadicalDefiningIdeal_sup_eq_top
    [IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
    [Group.IsSolvable (WithConv (G →ₐ[k] k))] (hJ : IsMaximalTorus k G.obj J) :
    ((unipotentRadicalDefiningIdeal G).lieSubalgebra (B := k)).toSubmodule ⊔
      (J.lieSubalgebra (B := k)).toSubmodule = ⊤ := by
  have := isMaximalTorus_iff_isIso.mp hJ
  have h := (CommHopfAlgCat.coinvariantsι
    (isNormal_unipotentRadicalDefiningIdeal G)).lieSubalgebra_kernelHopfIdeal_sup_eq_top_of_isIso J
  rwa [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι] at h

/-- **The Lie algebra of a smooth connected solvable closed subgroup is spanned by those of its
unipotent radical and of a maximal torus.** The torus cut out by `J` need only be maximal in the
closed subgroup cut out by `B`; a maximal torus of `G` contained in `B` is one, by
`TauCeti.HopfIdeal.IsMaximalTorus.map_of_le`. -/
theorem IsMaximalTorus.lieSubalgebra_unipotentRadical_sup_eq_lieSubalgebra
    [IsReduced (quotient G B)] [ConnectedSpace (PrimeSpectrum (quotient G B))]
    [Group.IsSolvable (WithConv (quotient G B →ₐ[k] k))]
    (hJ : IsMaximalTorus k (quotient G B).obj
      (J.map (Bialgebra.Quotient.mkBialgHom (R := k) B.toIdeal))) (hBJ : B ≤ J) :
    (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ⊔
      (J.lieSubalgebra (B := k)).toSubmodule = (B.lieSubalgebra (B := k)).toSubmodule := by
  let π := Bialgebra.Quotient.mkBialgHom (R := k) B.toIdeal
  have hπ : Function.Surjective π := Bialgebra.Quotient.mkBialgHom_surjective B.toIdeal
  -- The three Lie algebras are images under the differential of the inclusion of `B`.
  have hN : B.unipotentRadical.lieSubalgebra (B := k) =
      ((unipotentRadicalDefiningIdeal (quotient G B)).lieSubalgebra (B := k)).map
        (derivationCompLieHom (B := k) π) := by
    rw [unipotentRadical_def, lieSubalgebra_comapOfSurjective, CommHopfAlgCat.hom_mkQuotient]
  have hT : J.lieSubalgebra (B := k) =
      ((J.map π).lieSubalgebra (B := k)).map (derivationCompLieHom (B := k) π) := by
    rw [← lieSubalgebra_comapOfSurjective _ π hπ, comapOfSurjective_map_mkBialgHom hBJ]
  have hB : B.lieSubalgebra (B := k) = (derivationCompLieHom (B := k) π).range := by
    rw [← π.lieSubalgebra_kerOfSurjective hπ, kerOfSurjective_mkBialgHom]
  have h := hJ.lieSubalgebra_unipotentRadicalDefiningIdeal_sup_eq_top (G := quotient G B)
  rw [hN, hT, hB, LieSubalgebra.map_toSubmodule, LieSubalgebra.map_toSubmodule,
    ← Submodule.map_sup, h, Submodule.map_top, LieHom.range_toSubmodule]

/-- **The unipotent radical of a smooth connected solvable closed subgroup contains every smooth
unipotent closed subgroup of it.** In Hopf ideal order, `B ≤ J` says that the subgroup cut out by
`J` lies in the one cut out by `B`. -/
theorem unipotentRadical_le_of_smoothUnipotent
    [IsReduced (quotient G B)] [ConnectedSpace (PrimeSpectrum (quotient G B))]
    [Group.IsSolvable (WithConv (quotient G B →ₐ[k] k))] (hBJ : B ≤ J)
    (hJ : smoothUnipotentCommHopfAlgProperty k (quotient G J)) : B.unipotentRadical ≤ J := by
  have hJ' := (smoothUnipotentCommHopfAlgProperty_iff k _).mp hJ
  let _ : Algebra.Smooth k (quotient G J) := hJ'.1
  let _ : IsReduced (quotient G J) := isReduced_of_smooth k _
  -- The characters of the subgroup cut out by `B` are trivial on the unipotent subgroup.
  let φ := (CommHopfAlgCat.quotientMapOfLe G.obj hBJ).hom
  have hφ (x : GroupLike k (quotient G B)) : φ x = 1 :=
    congrArg GroupLike.val (groupLike_eq_one_of_forall_isUnipotentPoint hJ'.2
      ⟨φ x, x.isGroupLikeElem_val.map φ⟩)
  intro x hx
  rw [mem_unipotentRadical, unipotentRadicalDefiningIdeal_eq_characterKernelIdeal] at hx
  have h := (_root_.CommHopfAlgCat.characterKernelIdeal_toIdeal_le_ker_iff
    (quotient G B).obj φ.toAlgHom).mpr hφ hx
  rw [← mem_toIdeal, ← CommHopfAlgCat.mkQuotient_ker G.obj J, RingHom.mem_ker]
  simpa [φ] using h

end HopfIdeal

end TauCeti

namespace BialgHom

open TauCeti

variable {k : Type u} [Field k] [IsAlgClosed k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {X : Type*} [CommGroup X]

/-- **A rational point of a connected solvable subgroup that normalizes a diagonalizable subgroup
centralizes it.** Here `B` is a smooth connected solvable subgroup, for instance a Borel subgroup,
of an affine group of finite type over an algebraically closed field, and `B` contains the closed
subgroup `D(X)`, for instance a maximal torus. So `N_B(D(X)) = Z_B(D(X))` on rational points. -/
theorem mem_centralizerPointsSubgroup_of_conjugate_eq_self_of_mem_quotientPointsSubgroup
    {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π) {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hBπ : B ≤ HopfIdeal.kerOfSurjective π hπ) {n : WithConv (H →ₐ[k] k)}
    (hnπ : (HopfIdeal.kerOfSurjective π hπ).conjugate n = HopfIdeal.kerOfSurjective π hπ)
    (hnB : n ∈ CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k)) :
    n ∈ π.centralizerPointsSubgroup (CommAlgCat.of k k) := by
  let Q := FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H) B
  have : IsReduced Q := isReduced_of_smoothCommHopfAlgProperty hB.smooth
  have : ConnectedSpace (PrimeSpectrum Q) := hB.geometricallyConnected.connectedSpace
  have : Group.IsSolvable (WithConv (Q →ₐ[k] k)) := hB.geometricallySolvable.isSolvable
  let q : H →ₐc[k] Q := Bialgebra.Quotient.mkBialgHom B.toIdeal
  have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective (R := k) B.toIdeal
  let πB : Q →ₐc[k] MonoidAlgebra k X := Bialgebra.Quotient.liftBialgHom B.toIdeal π
    fun x hx ↦ (HopfIdeal.mem_kerOfSurjective π hπ).mp (hBπ hx)
  have hπq : πB.comp q = π := BialgHom.ext fun y ↦ by
    rw [BialgHom.comp_apply, Bialgebra.Quotient.mkBialgHom_apply]
    exact Bialgebra.Quotient.liftBialgHom_mk B.toIdeal π _ y
  have hπB : Function.Surjective πB := by
    rw [← hπq, BialgHom.coe_comp] at hπ
    exact hπ.of_comp
  obtain ⟨m, hmn⟩ := hnB
  obtain rfl : BialgHom.mapDomain q m = n := by
    rw [← hmn, CommHopfAlgCat.coe_quotientPointsHom, CommHopfAlgCat.hom_mkQuotient]
  -- As a point of `B`, the point `m` normalizes `D(X)`.
  have hm : m ∈ πB.normalizerPoints hπB := by
    have hker : HopfIdeal.kerOfSurjective π hπ =
        (HopfIdeal.kerOfSurjective πB hπB).comapOfSurjective q hq := by
      ext y
      rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_kerOfSurjective,
        HopfIdeal.mem_kerOfSurjective, ← BialgHom.comp_apply, hπq]
    rw [hker, BialgHom.mapDomain_apply, HopfIdeal.conjugate_comapOfSurjective] at hnπ
    exact (mem_normalizerPoints ..).mpr
      ((HopfIdeal.comapOfSurjective_eq_comapOfSurjective_iff ..).mp hnπ)
  -- Every function on `D(X)` is the restriction of a class function on `B`, so `m` acts trivially.
  have hspan : DiagonalizableGroup.groupLikeSpannedProperty k
      (FiniteTypeCommHopfAlgCat.quotient Q (HopfIdeal.kerOfSurjective πB hπB)) :=
    (DiagonalizableGroup.groupLikeSpannedProperty_iff k _).mpr <|
      (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv
        (HopfIdeal.kerLiftBialgEquiv πB hπB).toCoalgEquiv).mpr
          (MonoidAlgebra.groupLikeSetSpan_eq_top k X)
  have hw : normalizerCharacterHom πB hπB ⟨m, hm⟩ = 1 := by
    ext x
    obtain ⟨y, hy⟩ := hπB (MonoidAlgebra.single x 1)
    obtain ⟨c, hc, hcy⟩ := HopfIdeal.exists_mem_classFunctions_sub_mem_of_groupLikeSpanned hspan y
    rw [HopfIdeal.mem_kerOfSurjective, map_sub, sub_eq_zero, hy] at hcy
    have h := mem_weylInvariants_iff.mp (map_mem_weylInvariants πB hπB hc) _
      ((mem_weylGroup_iff_exists_normalizerCharacterHom_eq ..).mpr ⟨⟨m, hm⟩, rfl⟩)
    rw [hcy, MonoidAlgebra.domCongr_single] at h
    exact MonoidAlgebra.of_injective h
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker, ← hπq]
  exact centralizerHopfIdeal_comp_le_ker πB q
    ((normalizerCharacterHom_eq_one_iff_centralizerHopfIdeal_le_ker πB hπB _).mp hw)

end BialgHom

namespace TauCeti

open scoped TensorProduct

namespace HopfIdeal

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {B I : HopfIdeal k H}

/-- The case of an algebraically closed field and a diagonalizable subgroup. -/
private theorem mem_centralizerPoints_of_conjugate_eq_self_of_isAlgClosed [IsAlgClosed k]
    (hB : IsBorelCandidate k H B) (hBI : B ≤ I)
    (hI : DiagonalizableGroup.groupLikeSpannedProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    {g : WithConv (H →ₐ[k] k)}
    (hgB : g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k))
    (hg : I.conjugate g = I) :
    g ∈ I.centralizerPoints := by
  rw [← DiagonalizableGroup.essImage_coordinateRingFunctor] at hI
  obtain ⟨X, ⟨q⟩⟩ := hI
  let e : CommHopfAlgCat.quotient H.obj I ≅ _ := ((ObjectProperty.ι _).mapIso q).symm
  have hker := CommHopfAlgCat.kerOfSurjective_mkQuotient_comp_hom e
  rw [mem_centralizerPoints_iff_mem_quotientPointsSubgroup,
    BialgHom.centralizerHopfIdeal_mkBialgHom_of_kerOfSurjective_eq hker]
  rw [← hker] at hg hBI
  exact BialgHom.mem_centralizerPointsSubgroup_of_conjugate_eq_self_of_mem_quotientPointsSubgroup
    (X := X) (CommHopfAlgCat.mkQuotient_comp_hom_surjective e) hB hBI hg hgB

/-- **A rational point of a connected solvable subgroup that normalizes a subgroup of multiplicative
type centralizes it.** Here `B` cuts out a smooth connected solvable closed subgroup of an affine
group of finite type over an arbitrary field, for instance a Borel subgroup, and `I` cuts out a
closed subgroup of multiplicative type contained in it, for instance a torus. For `B = ⊥` the
ambient group itself is smooth, connected and solvable, and `g` is any of its rational points. -/
theorem conjugate_eq_self_iff_mem_centralizerPoints_of_multiplicativeType
    (hB : IsBorelCandidate k H B) (hBI : B ≤ I)
    (hI : multiplicativeTypeCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I))
    {g : WithConv (H →ₐ[k] k)}
    (hgB : g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k)) :
    I.conjugate g = I ↔ g ∈ I.centralizerPoints := by
  refine ⟨fun hg ↦ ?_, conjugate_eq_self_of_mem_centralizerPoints⟩
  let K := AlgebraicClosure k
  have hgK : AlgHom.pointsBaseChange K g ∈ CommHopfAlgCat.quotientPointsSubgroup _
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) B) (.of K K) := by
    rw [AlgHom.pointsBaseChange_apply]
    exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem B _).mp
      (CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup _ B (Algebra.ofId k K) hgB)
  -- Centralizing the subgroup can be tested over the algebraic closure.
  have h := mem_centralizerPoints_of_conjugate_eq_self_of_isAlgClosed (hB.baseChange (K := K))
    (CommHopfAlgCat.baseChangeHopfIdeal_mono hBI)
    ((DiagonalizableGroup.groupLikeSpannedProperty K).prop_of_iso
      (FiniteTypeCommHopfAlgCat.quotientBaseChangeIsoOfEq I _ rfl)
      ((multiplicativeTypeCommHopfAlgProperty_iff _ _).mp hI))
    hgK (by rw [← CommHopfAlgCat.baseChangeHopfIdeal_conjugate, hg])
  rw [mem_centralizerPoints_iff] at h ⊢
  intro x
  have hx := h (1 ⊗ₜ x)
  rw [HopfAlgebra.pointConjugationAlgHom_pointsBaseChange_tmul, ← TensorProduct.tmul_sub] at hx
  exact (CommHopfAlgCat.one_tmul_mem_baseChangeHopfIdeal_iff I _).mp hx

end HopfIdeal

end TauCeti
