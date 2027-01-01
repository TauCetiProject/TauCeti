/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Hom
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Kernel
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.CotangentFamily
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Finite
import TauCeti.Algebra.AlgebraicGroup.Isogeny.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Levi
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
import TauCeti.FieldTheory.IsAlgClosed.Units
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import TauCeti.GroupTheory.Divisible.FiniteKernel
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.RingTheory.Idempotents.Connected.Geometric
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Central isogenies and systems of root groups

Let `f : G → G'` be a central isogeny of affine group schemes of finite type over a commutative ring
`R`. Let `T` be a split maximal torus of `G` with root groups `x_i : 𝔾ₐ → G` for a root datum `P`.
Suppose that the geometric fibres of `G` are connected, and that the cotangent space of `G` at the
identity is projective, as for smooth `G`. We carry these data to `G'`.

* Let `T'` be a split torus in `G'` and let `f` restrict to a homomorphism `T → T'`. Then `T'` is
  a split maximal torus of `G'`. Here `f` can be any isogeny.
* Let the homomorphism `T → T'` be given by the map of characters of a morphism `Q → P` of root
  data. Then the composites `f ∘ x_i` are a system of root groups for `T'` and `Q`.

So a split group with root datum `P` yields a split group with root datum `Q`. The base ring is
arbitrary and the kernel of `f` need not be smooth, so this covers `SLₙ → PGLₙ` over `ℤ`.

The proofs reduce to points and to fibres. For the maximality of `T'`, let `g` be a geometric point
of `G` such that `f g` centralizes `T'`. Then `t ↦ g t g⁻¹ t⁻¹` is a homomorphism from the divisible
group of geometric points of `T` to the finite kernel of `f`, so it is trivial, and `g` is in `T`
(`MonoidHom.commute_of_commute_map_of_isRootableBy`). For the Lie algebra,
`f` can be inseparable on the fibres, and then `Lie G → Lie G'` is not surjective. But `Lie T'` and
the `Lie (f ∘ x_i)` are independent, as they have different weights
(`BialgHom.surjective_cotangentSpaceFamilyMap_of_hasConjugationWeight`), and `f` preserves the
dimensions of the fibres, so that these subspaces span.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.splitMaximalTorusOfIsogeny`: the split maximal torus
  `T'`.
* `TauCeti.SplitMaximalTorus.RootGroups.ofCentralIsogeny`: the system of root groups of `G'`.

## Main results

* `TauCeti.SplitMaximalTorus.cocharacter_comp_of_comp_eq`,
  `TauCeti.SplitMaximalTorus.mapDomain_corootPoints_of_comp_eq`: the cocharacters and the coroots of
  `T'` are images of those of `T`.
* `TauCeti.SplitMaximalTorus.RootGroups.ofCentralIsogeny_rootPoints`: the root groups on points.

## References

* B. Conrad, *Reductive group schemes*, §3.3 and Theorem 6.1.16(1).
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup TauCeti.CommHopfAlgCat WithConv
open scoped TensorProduct

universe u v w v' w'

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H K : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.FiniteType R K] {r : ℕ} {f : K ⟶ H}
  {T : SplitMaximalTorus R H r}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

section Centralizer

variable [Module.Projective R (Bialgebra.CotangentSpace R H)] (D : T.RootGroups P)
  {k : Type u} [Field k] [Algebra R k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum (k ⊗[R] H))]

include D in
/-- Over an algebraically closed field, the points which centralize a cocharacter of `T` that no
root kills are the points of `T`. -/
private theorem mem_range_of_mem_levi
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ i, DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ≠ 0) {g : WithConv (H →ₐ[R] k)}
    (hg : g ∈ Cocharacter.levi k (T.coordinateMap.hom.cocharacter ψ)) :
    g ∈ (T.coordinateMap.hom.mapDomain (A := k)).range := by
  have hconn : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := k) H)) := ‹_›
  have : Algebra.Smooth k (CommHopfAlgCat.baseChange (K := k) H) := (D.baseChange k).algebraSmooth
  have h := (D.baseChange k).levi_cocharacter_eq_range_sup_iSup_range ψ
  rw [iSup₂_eq_bot.2 fun i hi ↦ (hψ i hi).elim, sup_bot_eq, hom_baseChange_coordinateMap,
    BialgHom.cocharacter_monoidAlgebraBaseChange] at h
  obtain ⟨t, ht⟩ := h.le ((TauCeti.Cocharacter.baseChangePointsMulEquiv_mem_levi_iff _ g).mpr hg)
  refine ⟨(AlgHom.baseChangePointsMulEquiv (k := R) (K := k)).symm
    ((MonoidAlgebra.scalarTensorBialgEquiv
      (G := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) R k).toBialgHom.mapDomain t),
    (AlgHom.baseChangePointsMulEquiv (k := R) (K := k)).injective ?_⟩
  rw [← ht, BialgHom.monoidAlgebraBaseChange_def, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    BialgHom.baseChangePointsMulEquiv_mapDomain, MulEquiv.apply_symm_apply]

omit [Algebra.FiniteType R K] in
include D in
/-- **The centralizer of a torus modulo a finite subgroup.** Let `f : G → G'` be an isogeny.
If the image in `G'` of a geometric point `g` of `G` centralizes the image of `T`, then `g` is a
point of `T`. -/
private theorem mem_range_of_forall_commute_mapDomain (hf : IsIsogeny f)
    {g : WithConv (H →ₐ[R] k)}
    (hg : ∀ t, Commute (f.hom.mapDomain g) (f.hom.mapDomain (T.coordinateMap.hom.mapDomain t))) :
    g ∈ (T.coordinateMap.hom.mapDomain (A := k)).range := by
  have := (algebraMap R k).domain_nontrivial
  have : Infinite k := IsAlgClosed.instInfinite
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  -- No root kills the cocharacter `ψ`.
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Set.finite_range fun i ↦ Multiplicative.ofAdd (P.root i))
      (by rintro ⟨i, hi⟩; exact P.ne_zero i (ofAdd_eq_one.mp hi))
  refine mem_range_of_mem_levi D (fun i ↦ hψ _ ⟨i, rfl⟩)
    (BialgHom.mem_levi_of_infinite_commute_pointsHom _ ?_)
  have := BialgHom.finite_ker_mapDomain (K := k) hf.finite
  have hc (c : kˣ) :
      Commute g (Cocharacter.pointsHom k (T.coordinateMap.hom.cocharacter ψ) c) := by
    refine MonoidHom.commute_of_commute_map_of_isRootableBy (F := f.hom.mapDomain) _ (fun a ↦ ?_) c
    rw [BialgHom.pointsHom_cocharacter]
    exact hg _
  simpa only [hc, Set.ofPred_true] using Set.infinite_univ (α := kˣ)

end Centralizer

/-! ### The image of the torus -/

section Torus

variable [Module.Projective R (Bialgebra.CotangentSpace R H)] (D : T.RootGroups P)
  (hf : IsIsogeny f)
  (hconn : ∀ (E : Type u) [Field E] [Algebra R E] [IsAlgClosed E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
  {n : ℕ} (π : K ⟶ (DiagonalizableGroup.coordinateRing R
    (SplitTorus.characterGroup (ULift.{u} (Fin n)))).obj) (hπ : Function.Surjective π.hom)
  (p : Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
  (h : (MonoidAlgebra.mapDomainBialgHom R p).comp π.hom = T.coordinateMap.hom.comp f.hom)

/-- **The image of a split maximal torus under an isogeny.** Let `f : G → G'` be an isogeny, and let
`T` be a split maximal torus of `G` with a system of root groups. Let `T'` be a split torus in `G'`,
given by the restriction of functions `π`, such that `f` restricts to a homomorphism `T → T'`, given
by the homomorphism `p` of characters. Then `T'` is a split maximal torus of `G'`. -/
noncomputable def splitMaximalTorusOfIsogeny : SplitMaximalTorus R K n :=
  .ofCentralizer π hπ fun k _ _ _ x hx ↦ by
    have := hconn k
    have hpt (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] k)) :
        f.hom.mapDomain (T.coordinateMap.hom.mapDomain t) =
          π.hom.mapDomain ((MonoidAlgebra.mapDomainBialgHom R p).mapDomain t) := by
      rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← h,
        BialgHom.mapDomain_comp]
    obtain ⟨g, rfl⟩ : ∃ g, f.hom.mapDomain g = x := by
      obtain ⟨g, hg⟩ := hf.mapPointsFunctor_app_surjective k x
      exact ⟨g, (BialgHom.mapDomain_apply _ _).trans
        ((CommHopfAlgCat.Hom.mapPointsFunctor_app_apply f (CommAlgCat.of R k) g).symm.trans hg)⟩
    obtain ⟨t, rfl⟩ := mem_range_of_forall_commute_mapDomain D hf (k := k) (g := g) fun t ↦ by
      rw [hpt]
      exact (hx _).symm
    exact ⟨_, (hpt t).symm⟩

/-- The image of a split maximal torus under an isogeny is given by the restriction of
functions that defines it. -/
@[simp]
theorem splitMaximalTorusOfIsogeny_coordinateMap :
    (D.splitMaximalTorusOfIsogeny hf hconn π hπ p h).coordinateMap = π :=
  ofCentralizer_coordinateMap _ _ _

end Torus

/-! ### The root groups -/

omit [Algebra.FiniteType R K] in
/-- A root group stays a closed immersion after a central isogeny. Indeed, a point `x_i(a)` of the
kernel is central, so `x_i(c² a) = x_i(a)` for the values `c` of the coroot `α_i^∨`, and `a = 0`. -/
private theorem comp_rootHom_surjective (D : T.RootGroups P) (hf : IsCentralIsogeny f) (i : ι) :
    Function.Surjective (f ≫ D.rootHom i).hom := by
  have hfin : (f ≫ D.rootHom i).hom.toAlgHom.Finite :=
    AlgHom.Finite.comp (g := (D.rootHom i).hom.toAlgHom)
      (.of_surjective _ (D.rootHom_surjective i)) hf.finite
  refine (_root_.CommHopfAlgCat.Hom.surjective_iff_kernelHopfIdeal_eq_augmentation_of_finite _
    hfin).mpr (le_antisymm (HopfIdeal.le_augmentation _ _ _) fun x hx ↦ ?_)
  -- The universal point `a` of the kernel of `𝔾ₐ → G'`, with values in `S`.
  let J := kernelHopfIdeal (f ≫ D.rootHom i)
  let S := SymmetricAlgebra R R ⧸ J.toIdeal
  let q : WithConv (SymmetricAlgebra R R →ₐ[R] S) := toConv (Ideal.Quotient.mkₐ R J.toIdeal)
  obtain ⟨a, hq⟩ := (gaPointsMulEquiv (R := R) (A := S)).symm.surjective q
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  have hcent : HopfAlgebra.IsCentralPoint (D.rootPoints i (.ofAdd a)) := by
    refine isCentralPoint_of_mapDomain_eq_one hf.isCentral_kernelHopfIdeal ?_
    rw [rootPoints_ofAdd, hq, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
      BialgHom.mapDomain_apply]
    refine (mapPointsFunctor_app_eq_one_iff (f ≫ D.rootHom i) (CommAlgCat.of R S) q).mpr ?_
    exact (mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun y hy ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have ha : a = 0 := by
    let c := LaurentPolynomial.genericUnit S
    have h := (hcent.commute_mapValue (IsScalarTower.toAlgHom R S (LaurentPolynomial S))
      (T.corootPoints P i c)).symm.eq
    rw [mapValue_rootPoints, corootPoints_mul_rootPoints, mul_left_inj,
      (D.rootPoints_injective i).eq_iff, Multiplicative.ofAdd.injective.eq_iff, P.pairing_same,
      LaurentPolynomial.genericUnit_zpow_val, IsScalarTower.coe_toAlgHom',
      LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_comm,
      ← LaurentPolynomial.single_eq_C_mul_T] at h
    simpa [LaurentPolynomial.C_apply] using congr(($h).coeff 2)
  have hq' : q = 1 := by rw [← hq, ha, ofAdd_zero, map_one]
  have h := congr($(hq').ofConv x)
  rw [AlgHom.convOne_apply, (HopfIdeal.mem_augmentation _ _).mp hx, map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

section RootGroups

variable {ι' : Type v'} {Y' : Type w'} [AddCommGroup Y'] {n : ℕ}
  {Q : RootDatum ι' (ULift.{u} (Fin n) →₀ ℤ) Y'} {T' : SplitMaximalTorus R K n} (φ : Q.Hom P)

/-- Let a homomorphism `f : G → G'` restrict to the homomorphism `T → T'` of tori given by the map
of characters of a morphism `φ` of root data. Then `f` carries the cocharacter of a coweight `y` to
the cocharacter of the coweight `φ.coweightMap y`. -/
theorem _root_.TauCeti.SplitMaximalTorus.cocharacter_comp_of_comp_eq
    (h : (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
      T'.coordinateMap.hom = T.coordinateMap.hom.comp f.hom) (y : Y) :
    (T.cocharacter P y).comp f.hom = T'.cocharacter Q (φ.coweightMap y) := by
  rw [cocharacter_def, cocharacter_def, BialgHom.cocharacter_comp_of_comp_eq _ h.symm]
  congr 1
  refine MonoidHom.ext fun x ↦ ?_
  rw [MonoidHom.comp_apply, LinearMap.coweightCocharacter_apply,
    LinearMap.coweightCocharacter_apply]
  exact congr(Multiplicative.ofAdd ($(φ.weight_coweight_transpose_apply Q P y) x.toAdd))

end RootGroups

/-! ### The system of root groups -/

section Cotangent

/-- The cotangent space of a fibre of an affine group is that of the fibre of the group. -/
private theorem finrank_tensorProduct_cotangentSpace (κ : Type u) [Field κ]
    [Algebra R κ] (L : CommHopfAlgCat.{u} R) :
    Module.finrank κ (κ ⊗[R] Bialgebra.CotangentSpace R L) =
      Module.finrank κ (Derivation κ (CommHopfAlgCat.baseChange (K := κ) L)
        (Bialgebra.CounitAlgebra κ (CommHopfAlgCat.baseChange (K := κ) L) κ)) :=
  (Bialgebra.cotangentSpaceBaseChangeEquiv R κ L).finrank_eq.trans
    Derivation.finrank_eq_finrank_cotangentSpace.symm

omit [Algebra.FiniteType R H] [Algebra.FiniteType R K] in
/-- An isogeny from an affine group with smooth fibres preserves the dimensions of the fibres of the
cotangent space at the identity. -/
private theorem finrank_tensorProduct_cotangentSpace_eq_of_isIsogeny
    (hf : IsIsogeny f) (κ : Type u) [Field κ] [Algebra R κ] [Algebra.Smooth κ (κ ⊗[R] H)] :
    Module.finrank κ (κ ⊗[R] Bialgebra.CotangentSpace R K) =
      Module.finrank κ (κ ⊗[R] Bialgebra.CotangentSpace R H) := by
  have : Algebra.Smooth κ (CommHopfAlgCat.baseChange (K := κ) H) := ‹_›
  rw [finrank_tensorProduct_cotangentSpace, finrank_tensorProduct_cotangentSpace]
  exact hf.baseChange.finrank_lie_eq.symm

end Cotangent

section Smooth

variable [Module.Projective R (Bialgebra.CotangentSpace R H)] (D : T.RootGroups P)
  (hconn : ∀ (E : Type u) [Field E] [Algebra R E] [IsAlgClosed E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))

include D hconn in
/-- The fibres of a group with a system of root groups and connected geometric fibres are smooth. -/
private theorem smooth_tensorProduct (κ : Type u) [Field κ] [Algebra R κ] :
    Algebra.Smooth κ (κ ⊗[R] H) := by
  have := hconn (AlgebraicClosure κ)
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := κ) H)) :=
    connectedSpace_primeSpectrum_tensorProduct_of_tower R κ (AlgebraicClosure κ) H
  exact (D.baseChange κ).algebraSmooth

end Smooth

section RootGroups

variable {ι' : Type v'} {Y' : Type w'} [AddCommGroup Y']
  {Q : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'} {T' : SplitMaximalTorus R K r}

/-- If an isogeny restricts to a homomorphism between split tori of the same rank, then this
homomorphism is injective on characters, because its cokernel on characters is finite. -/
private theorem injective_of_isIsogeny_of_comp_eq [Nontrivial R] (hf : IsIsogeny f)
    (p : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ULift.{u} (Fin r) →₀ ℤ)
    (h : (MonoidAlgebra.mapDomainBialgHom R p.toAddMonoidHom.toMultiplicative).comp
      T'.coordinateMap.hom = T.coordinateMap.hom.comp f.hom) : Function.Injective p := by
  let q := CommHopfAlgCat.ofHom
    (MonoidAlgebra.mapDomainBialgHom R p.toAddMonoidHom.toMultiplicative)
  have hq : q.hom.toAlgHom.Finite := by
    refine .of_comp_finite (f := T'.coordinateMap.hom.toAlgHom) ?_
    rw [← BialgHom.comp_toAlgHom, CommHopfAlgCat.hom_ofHom, h, BialgHom.comp_toAlgHom]
    exact .comp (.of_surjective _ T.surjective) hf.finite
  have := moduleFinite_quotient_kernelHopfIdeal hq
  have := (DiagonalizableGroup.moduleFinite_kernelCoordinate_iff R _).mp this
  -- The quotient of the multiplicative copy of the lattice is the quotient of the lattice.
  have : Finite ((ULift.{u} (Fin r) →₀ ℤ) ⧸ LinearMap.range p) := this
  have h₁ := p.finrank_range_add_finrank_ker
  rw [(Submodule.finiteQuotient_iff _).mp this, add_eq_left, Submodule.finrank_eq_zero] at h₁
  exact LinearMap.ker_eq_bot.mp h₁

/-- A root group of `G` followed by `f` is normalized by `T'` through the corresponding root. -/
private theorem hasConjugationWeight_comp_rootHom (D : T.RootGroups P) (hf : IsIsogeny f)
    (φ : Q.Hom P)
    (h : (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
      T'.coordinateMap.hom = T.coordinateMap.hom.comp f.hom) (i : ι') :
    (f ≫ D.rootHom (φ.indexEquiv i)).hom.HasConjugationWeight T'.coordinateMap.hom
      (.ofAdd (Q.root i)) := by
  cases subsingleton_or_nontrivial R
  · refine BialgHom.hasConjugationWeight_iff_forall.mpr fun A _ _ t a ↦ ?_
    have := Module.subsingleton R A
    exact WithConv.ext (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)
  refine (BialgHom.hasConjugationWeight_mapDomainBialgHom_comp_iff
    (p := φ.weightMap.toAddMonoidHom.toMultiplicative)
    (injective_of_isIsogeny_of_comp_eq hf _ h)).mp ?_
  rw [h]
  have := (D.hasConjugationWeight (φ.indexEquiv i)).comp f.hom
  rw [← φ.root_weightMap_apply Q P i] at this
  exact this

/-- The Lie algebra of `G'` is the sum of those of `T'` and of the images of the root groups of `G`.
The family is indexed by the roots of `G`. -/
private theorem range_sup_iSup_range_comp_rootHom_eq_top
    [Module.Projective R (Bialgebra.CotangentSpace R H)] (D : T.RootGroups P)
    (hf : IsCentralIsogeny f)
    (hconn : ∀ (E : Type u) [Field E] [Algebra R E] [IsAlgClosed E],
      ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
    (φ : Q.Hom P)
    (h : (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
      T'.coordinateMap.hom = T.coordinateMap.hom.comp f.hom) :
    LinearMap.range (Derivation.dualCotangentMap T'.coordinateMap.hom) ⊔
      ⨆ i, LinearMap.range (Derivation.dualCotangentMap (f ≫ D.rootHom i).hom) = ⊤ := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (Module.Dual R (Bialgebra.CotangentSpace R K))
    exact Subsingleton.elim _ _
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  have : Algebra.Smooth R (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :=
    SplitTorus.algebraSmooth_coordinateRing R _
  refine Derivation.range_dualCotangentMap_sup_iSup_range_eq_top_of_bijective ?_
  have hH : Function.Bijective (T.coordinateMap.hom.cotangentSpaceFamilyMap
      fun i ↦ (D.rootHom i).hom) :=
    ⟨BialgHom.cotangentSpaceFamilyMap_injective_of_range_eq_top D.range_sup_iSup_range_eq_top,
      BialgHom.surjective_cotangentSpaceFamilyMap_of_hasConjugationWeight
        T.surjective D.rootHom_surjective D.hasConjugationWeight
        (Multiplicative.ofAdd.injective.comp P.root.injective)
        fun i hi ↦ P.ne_zero i (ofAdd_eq_one.mp hi)⟩
  have hK : Function.Surjective (T'.coordinateMap.hom.cotangentSpaceFamilyMap
      fun i ↦ (f ≫ D.rootHom i).hom) := by
    refine BialgHom.surjective_cotangentSpaceFamilyMap_of_hasConjugationWeight
      (α := fun i ↦ .ofAdd (Q.root (φ.indexEquiv.symm i))) T'.surjective
      (comp_rootHom_surjective D hf) (fun i ↦ ?_)
      (Multiplicative.ofAdd.injective.comp (Q.root.injective.comp φ.indexEquiv.symm.injective))
      fun i hi ↦ Q.ne_zero _ (ofAdd_eq_one.mp hi)
    have := hasConjugationWeight_comp_rootHom D hf.isIsogeny φ h (φ.indexEquiv.symm i)
    rwa [Equiv.apply_symm_apply] at this
  refine LinearMap.bijective_of_surjective_of_forall_finrank_residueField_le _ hK fun p ↦ ?_
  have := smooth_tensorProduct D hconn p.asIdeal.ResidueField
  rw [finrank_tensorProduct_cotangentSpace_eq_of_isIsogeny hf.isIsogeny]
  exact (LinearEquiv.baseChange R p.asIdeal.ResidueField _ _
    (LinearEquiv.ofBijective _ hH)).finrank_eq.le

/-- The values of a coroot of `G'` are the images of those of the corresponding coroot of `G`. -/
theorem _root_.TauCeti.SplitMaximalTorus.mapDomain_corootPoints_of_comp_eq (φ : Q.Hom P)
    (h : (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
      T'.coordinateMap.hom = T.coordinateMap.hom.comp f.hom) (i : ι') {A : Type*} [CommRing A]
    [Algebra R A] (c : Aˣ) :
    f.hom.mapDomain (T.corootPoints P (φ.indexEquiv i) c) = T'.corootPoints Q i c := by
  rw [corootPoints_def, corootPoints_def, ← Cocharacter.pointsHom_comp,
    cocharacter_comp_of_comp_eq φ h, φ.coroot_coweightMap_apply Q P, Equiv.symm_apply_apply]

/-- **The root groups of the target of a central isogeny.** Let `f : G → G'` be a central isogeny,
and let `T` be a split maximal torus of `G` with a system of root groups for the root datum `P`. Let
`T'` be a split maximal torus of `G'`, and let `f` restrict to the homomorphism `T → T'` given by
the map of characters of a morphism `φ` of root data from `Q` to `P`. Then the root groups of `G`,
followed by `f`, are a system of root groups of `G'` for `T'` and `Q`. -/
noncomputable def ofCentralIsogeny
    [Module.Projective R (Bialgebra.CotangentSpace R H)] (D : T.RootGroups P)
    (hf : IsCentralIsogeny f)
    (hconn : ∀ (E : Type u) [Field E] [Algebra R E] [IsAlgClosed E],
      ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
    (φ : Q.Hom P)
    (h : (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
      T'.coordinateMap.hom = T.coordinateMap.hom.comp f.hom) :
    T'.RootGroups Q where
  rootHom i := f ≫ D.rootHom (φ.indexEquiv i)
  rootHom_surjective i := comp_rootHom_surjective D hf _
  hasConjugationWeight := hasConjugationWeight_comp_rootHom D hf.isIsogeny φ h
  range_sup_iSup_range_eq_top := by
    rw [φ.indexEquiv.iSup_comp (g := fun i ↦ LinearMap.range
      (Derivation.dualCotangentMap (f ≫ D.rootHom i).hom))]
    exact range_sup_iSup_range_comp_rootHom_eq_top D hf hconn φ h
  mapDomain_mul_opposite i A _ _ a b c hc := by
    simp only [CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      RootPairing.Hom.indexEquiv_reflectionPerm, ← mapDomain_corootPoints_of_comp_eq φ h,
      ← map_mul]
    exact congrArg _ (D.mapDomain_mul_opposite _ A a b c hc)

section API

variable [Module.Projective R (Bialgebra.CotangentSpace R H)] (D : T.RootGroups P)
  (hf : IsCentralIsogeny f)
  (hconn : ∀ (E : Type u) [Field E] [Algebra R E] [IsAlgClosed E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
  (φ : Q.Hom P)
  (h : (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
    T'.coordinateMap.hom = T.coordinateMap.hom.comp f.hom) (i : ι')

/-- The root groups of the target of a central isogeny are those of the source, followed by the
isogeny. -/
@[simp]
theorem ofCentralIsogeny_rootHom :
    (D.ofCentralIsogeny hf hconn φ h).rootHom i = f ≫ D.rootHom (φ.indexEquiv i) :=
  (rfl)

/-- On points, the root groups of the target of a central isogeny are the images of those of the
source. -/
@[simp]
theorem ofCentralIsogeny_rootPoints {A : Type*} [CommRing A] [Algebra R A] (a : Multiplicative A) :
    (D.ofCentralIsogeny hf hconn φ h).rootPoints i a =
      f.hom.mapDomain (D.rootPoints (φ.indexEquiv i) a) := by
  rw [← ofAdd_toAdd a, rootPoints_ofAdd, rootPoints_ofAdd, ofCentralIsogeny_rootHom,
    CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

end API

end RootGroups

end TauCeti.SplitMaximalTorus.RootGroups
