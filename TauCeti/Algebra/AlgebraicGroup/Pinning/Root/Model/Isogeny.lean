/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Homomorphism
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Kernel
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Central
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Root.System
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.RootSystem.Isogeny.Basic

/-!
# Pinned isogenies and their kernels

Let `G' = Spec H'` and `G = Spec H` be split reductive groups with root models for root data `P'`
and `P`, and let `f : P → P'` be a morphism of root data. Consider a homomorphism `G' → G` that
restricts to the homomorphism of split maximal tori given by `f`, for example a pinned homomorphism
over `f` (`TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom`).

* Over a field of characteristic zero, `G' → G` is dominant if `f` is injective on weights, as for
  `GL₂ → PGL₂`.
* Over a field of characteristic zero, `G' → G` is a central isogeny if `f` is injective on weights
  and on coweights. The two conditions are exchanged by passing to the dual root data. So if `f`
  comes from a central isogeny `G₁ → G₂`, then the homomorphism of dual groups over `f.flip` is a
  central isogeny too.
* If the torus of `G'` contains the kernel, as for every central isogeny of reductive groups in
  characteristic zero, then the kernel is the diagonalizable group with character group `X' ⧸ p X`,
  where `p : X → X'` is the map of weights. For the dual groups of `G₁ → G₂` this is
  `X_*(T₂) ⧸ X_*(T₁)`. This part holds for every homomorphism `p` of weight lattices, which need not
  come from a morphism of root data, and over every base ring with connected spectrum.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.kernelPointsMulEquiv`: the `A`-points of the kernel are the
  homomorphisms `X' ⧸ p X → Aˣ`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.kernelHopfIdeal_eq_kerOfSurjective`: the kernel is the closed
  subgroup `D(X' ⧸ p X)` of the torus.
* `TauCeti.SplitMaximalTorus.RootModel.injective_of_weightMap_injective` and
  `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom.injective`: over a field of characteristic zero,
  a morphism of root data that is injective on weights gives a dominant homomorphism.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom.isCentralIsogeny`: over a field of characteristic
  zero, a pinned homomorphism over a morphism of root data that is injective on both lattices is a
  central isogeny. This is a case of the theorem on homomorphisms of reductive groups that restrict
  to the homomorphism of tori given by such a morphism.
* `TauCeti.SplitMaximalTorus.RootModel.definingIdeal_le_kernelHopfIdeal`: then the torus contains
  the kernel, as `TauCeti.SplitMaximalTorus.RootModel.kernelHopfIdeal_eq_kerOfSurjective` requires.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.16.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §§4.1 and 5.3.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} {b : P.Base} {b' : P'.Base}
  {r r' : ℕ}

section Kernel

variable {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)]
  {H H' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  [Module.Projective k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H')]
  {T : SplitMaximalTorus k H r} {T' : SplitMaximalTorus k H' r'} {B : HopfIdeal k H}
  {B' : HopfIdeal k H'} {M : T.RootModel B b} {M' : T'.RootModel B' b'} {p : X →ₗ[ℤ] X'}
  {φ : H ⟶ H'}
  (hφ : T'.coordinateMap.hom.comp φ.hom =
    (MonoidAlgebra.mapDomainBialgHom k (M.characterMap M' p).toMultiplicative).comp
      T.coordinateMap.hom)
  (hker : T'.definingIdeal ≤ CommHopfAlgCat.kernelHopfIdeal φ)
include hφ hker

/-- **The kernel is diagonalizable with character group the cokernel of the map of weights.** Let
`Spec H' → Spec H` restrict to the homomorphism of split maximal tori given by a homomorphism
`p : X → X'` of weight lattices, and suppose that the torus of `Spec H'` contains the kernel. Then
the kernel is the closed subgroup `D(X' ⧸ p X)` of this torus. -/
theorem kernelHopfIdeal_eq_kerOfSurjective :
    CommHopfAlgCat.kernelHopfIdeal φ =
      HopfIdeal.kerOfSurjective (M'.quotientCoordinateMap p.range)
        (M'.quotientCoordinateMap_surjective _) := by
  simp only [quotientCoordinateMap_def]
  exact DiagonalizableGroup.kernelHopfIdeal_eq_kerOfSurjective_of_range_eq_ker k _ T.surjective
    T'.surjective hφ (T'.definingIdeal_eq_kerOfSurjective ▸ hker) _
    (M'.quotientCharacter_surjective _) (M.range_characterMap M' p)

/-- **The points of the kernel.** Under the hypotheses of `kernelHopfIdeal_eq_kerOfSurjective`, the
kernel of `Spec H' → Spec H` on `A`-points is the group of homomorphisms `X' ⧸ p X → Aˣ`. The
point attached to `χ` is computed in the torus by `coe_kernelPointsMulEquiv_apply`. -/
def kernelPointsMulEquiv (A : Type*) [CommRing A] [Algebra k A] :
    (Multiplicative (X' ⧸ p.range) →* Aˣ) ≃* (BialgHom.mapDomain (A := A) φ.hom).ker :=
  (M'.quotientPointsMulEquiv _ A).trans <| MulEquiv.subgroupCongr <| by
    rw [← HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range _
      (M'.quotientCoordinateMap_surjective _) (CommAlgCat.of k A)]
    ext g
    rw [← kernelHopfIdeal_eq_kerOfSurjective hφ hker, MonoidHom.mem_ker, BialgHom.mapDomain_apply]
    exact (CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff φ (CommAlgCat.of k A) g).symm

/-- The point of the kernel attached to `χ : X' ⧸ p X → Aˣ` is the point of the torus given by `χ`
on the classes of characters. -/
@[simp]
theorem coe_kernelPointsMulEquiv_apply {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (X' ⧸ p.range) →* Aˣ) :
    (kernelPointsMulEquiv hφ hker A χ : WithConv (H' →ₐ[k] A)) =
      M'.torusPoints (χ.comp p.range.mkQ.toAddMonoidHom.toMultiplicative) := by
  rw [kernelPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    coe_quotientPointsMulEquiv_apply]

/-- A point of the kernel is the point of the torus given by the homomorphism `X' ⧸ p X → Aˣ`
attached to it. -/
@[simp]
theorem torusPoints_kernelPointsMulEquiv_symm {A : Type*} [CommRing A] [Algebra k A]
    (g : (BialgHom.mapDomain (A := A) φ.hom).ker) :
    M'.torusPoints (((kernelPointsMulEquiv hφ hker A).symm g).comp
      p.range.mkQ.toAddMonoidHom.toMultiplicative) = g := by
  rw [← coe_kernelPointsMulEquiv_apply hφ hker, MulEquiv.apply_symm_apply]

/-- The parametrization of the points of the kernel is natural in the `k`-algebra. -/
theorem mapValue_kernelPointsMulEquiv {A A' : Type*} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] (q : A →ₐ[k] A') (χ : Multiplicative (X' ⧸ p.range) →* Aˣ) :
    q.mapValue (kernelPointsMulEquiv hφ hker A χ : WithConv (H' →ₐ[k] A)) =
      kernelPointsMulEquiv hφ hker A' ((Units.map q.toMonoidHom).comp χ) := by
  simpa only [coe_kernelPointsMulEquiv_apply, coe_quotientPointsMulEquiv_apply] using
    M'.mapValue_quotientPointsMulEquiv _ q χ

end Kernel

section Field

variable {k : Type u} [Field k] [CharZero k] {H H' : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.FiniteType k H'] {f : P.Hom P'} {φ : H ⟶ H'}

/-- **A morphism of root data that is injective on weights gives a dominant homomorphism.** Over a
field of characteristic zero, let `Spec H' → Spec H` be a homomorphism of reductive groups that
restricts to the homomorphism of split maximal tori given by `f : P → P'`. If `f` is injective on
weights, then the homomorphism is injective on coordinate rings. -/
theorem injective_of_weightMap_injective {T : SplitMaximalTorus k H r}
    {T' : SplitMaximalTorus k H' r'} {B : HopfIdeal k H} {B' : HopfIdeal k H'}
    {M : T.RootModel B b} {M' : T'.RootModel B' b'}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    (hφ : T'.coordinateMap.hom.comp φ.hom =
      (MonoidAlgebra.mapDomainBialgHom k (M.characterMap M' f.weightMap).toMultiplicative).comp
        T.coordinateMap.hom)
    (hf : Function.Injective f.weightMap) : Function.Injective φ.hom :=
  injective_of_injective_of_forall_mem_nontrivialAdjointWeights hφ (M.characterMap_injective M' hf)
    hH hH' fun _ ↦ M.characterMap_mem_nontrivialAdjointWeights M' f

/-- **A morphism of root data that is injective on both lattices gives a central isogeny.** Over a
field of characteristic zero, let `Spec H' → Spec H` be a homomorphism of reductive groups that
restricts to the homomorphism of split maximal tori given by `f : P → P'`. If `f` is injective on
weights and on coweights, then the homomorphism is a central isogeny. -/
theorem isCentralIsogeny_of_weightMap_injective_of_coweightMap_injective
    {T : SplitMaximalTorus k H r} {T' : SplitMaximalTorus k H' r'} {B : HopfIdeal k H}
    {B' : HopfIdeal k H'} {M : T.RootModel B b} {M' : T'.RootModel B' b'}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    (hφ : T'.coordinateMap.hom.comp φ.hom =
      (MonoidAlgebra.mapDomainBialgHom k (M.characterMap M' f.weightMap).toMultiplicative).comp
        T.coordinateMap.hom)
    (hf : Function.Injective f.weightMap) (hf' : Function.Injective f.coweightMap) :
    CommHopfAlgCat.IsCentralIsogeny φ := by
  have : Module.Finite ℤ X' := .equiv M'.characterEquiv.symm
  have : Finite (X' ⧸ f.weightMap.range) := by
    have := (RootPairingIsogeny.ofHom f hf hf').weightMap_finiteIndex
    rw [RootPairingIsogeny.ofHom_weightMap] at this
    have : Finite (X' ⧸ f.weightMap.range.toAddSubgroup) :=
      AddSubgroup.finite_quotient_of_finiteIndex
    exact .of_equiv _ f.weightMap.range.quotientAddSubgroupEquiv.toEquiv
  have : Finite (_ ⧸ (M.characterMap M' f.weightMap).toMultiplicative.range) := by
    rw [M.range_characterMap M' f.weightMap]
    exact .of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective _
      (M'.quotientCharacter_surjective f.weightMap.range)).symm.toEquiv
  exact (isIsogeny_of_injective_of_forall_mem_nontrivialAdjointWeights hφ
    (M.characterMap_injective M' hf) hH hH' fun _ ↦
      M.characterMap_mem_nontrivialAdjointWeights M' f).isCentralIsogeny_of_charZero
        hH'.geometricallyConnected

/-- **The torus contains the kernel.** Under the hypotheses of
`isCentralIsogeny_of_weightMap_injective_of_coweightMap_injective`, the split maximal torus of
`Spec H'` contains the kernel of `Spec H' → Spec H`. -/
theorem definingIdeal_le_kernelHopfIdeal {T : SplitMaximalTorus k H r}
    {T' : SplitMaximalTorus k H' r'} {B : HopfIdeal k H} {B' : HopfIdeal k H'}
    {M : T.RootModel B b} {M' : T'.RootModel B' b'}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    (hφ : T'.coordinateMap.hom.comp φ.hom =
      (MonoidAlgebra.mapDomainBialgHom k (M.characterMap M' f.weightMap).toMultiplicative).comp
        T.coordinateMap.hom)
    (hf : Function.Injective f.weightMap) (hf' : Function.Injective f.coweightMap) :
    T'.definingIdeal ≤ CommHopfAlgCat.kernelHopfIdeal φ :=
  T'.definingIdeal_le_of_isCentral hH'
    (isCentralIsogeny_of_weightMap_injective_of_coweightMap_injective hH hH' hφ hf
      hf').isCentral_kernelHopfIdeal

variable [Algebra.Smooth k H] [Algebra.Smooth k H'] {p : Pinning k H r} {p' : Pinning k H' r'}
  {M : p.torus.RootModel p.borel b} {M' : p'.torus.RootModel p'.borel b'}
  (h : M.IsPinnedHom M' f φ)
  (hf : Function.Injective f.weightMap)
include h hf

/-- A pinned homomorphism over a morphism of root data that is injective on weights is dominant,
over a field of characteristic zero: it is injective on coordinate rings. -/
theorem IsPinnedHom.injective : Function.Injective φ.hom :=
  injective_of_weightMap_injective
    (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mp p.reductive)
    (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mp p'.reductive)
    h.coordinateMap_comp_hom hf

variable (hf' : Function.Injective f.coweightMap)
include hf'

/-- **Pinned isogenies.** Over a field of characteristic zero, a pinned homomorphism over a morphism
of root data that is injective on weights and on coweights is a central isogeny. -/
theorem IsPinnedHom.isCentralIsogeny : CommHopfAlgCat.IsCentralIsogeny φ :=
  isCentralIsogeny_of_weightMap_injective_of_coweightMap_injective
    (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mp p.reductive)
    (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mp p'.reductive)
    h.coordinateMap_comp_hom hf hf'

/-- Over a field of characteristic zero, the torus of the pinning of `Spec H'` contains the kernel
of a pinned homomorphism over a morphism of root data that is injective on weights and on
coweights. -/
theorem IsPinnedHom.definingIdeal_le_kernelHopfIdeal :
    p'.torus.definingIdeal ≤ CommHopfAlgCat.kernelHopfIdeal φ :=
  RootModel.definingIdeal_le_kernelHopfIdeal
    (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mp p.reductive)
    (reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mp p'.reductive)
    h.coordinateMap_comp_hom hf hf'

end Field

end TauCeti.SplitMaximalTorus.RootModel
