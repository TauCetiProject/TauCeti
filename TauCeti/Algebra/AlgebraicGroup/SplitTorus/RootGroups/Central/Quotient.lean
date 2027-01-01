/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Quotient
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteFlat
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Central.Isogeny
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Smooth
import TauCeti.Algebra.AlgebraicGroup.Centralizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Smooth
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Reductive
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.RingTheory.Idempotents.Connected.Geometric
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Central quotients of split groups

Let `G` be a smooth affine group scheme with connected geometric fibres over a commutative ring `R`,
for instance a reductive one. Let `T = D(X)` be a split maximal torus of `G` with a system of root
groups for a root datum `P`.

* For a homomorphism `p : Y → X`, the kernel `D(X ⧸ p(Y))` of `T → D(Y)` is central in `G` exactly
  when `p(Y)` contains the roots, if `R` is nonzero.
* Let `φ : Q → P` be a morphism of root data of the same rank, injective on characters. Then the
  kernel `Z` of the corresponding homomorphism of tori is finite and central, and `G ⧸ Z` is a
  smooth affine group scheme with connected geometric fibres. It has a split maximal torus and a
  system of root groups for the root datum `Q`, both images of those of `G`. If `P` is reduced, then
  `G ⧸ Z` is reductive.

Every sublattice of finite index in `X` that contains the roots is the character lattice of such a
root datum `Q`, with the restrictions of the coroots. The group `Z` need not be smooth.

For centrality we show that the centralizer of `D(X ⧸ p(Y))` is `G`. The centralizer is smooth, as
`D(X ⧸ p(Y))` is diagonalizable, so by Nakayama's lemma this can be checked on the fibres. There it
says that `D(X ⧸ p(Y))` acts trivially on the Lie algebra.

## Main definitions

* `TauCeti.SplitMaximalTorus.torusKernel`: the subgroup `Z`.
* `TauCeti.SplitMaximalTorus.RootGroups.centralQuotient`,
  `TauCeti.SplitMaximalTorus.RootGroups.centralQuotientι`: the group `G ⧸ Z` and the projection.
* `TauCeti.SplitMaximalTorus.RootGroups.centralQuotientTorus`,
  `TauCeti.SplitMaximalTorus.RootGroups.centralQuotientRootGroups`: its split maximal torus and its
  root groups.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.isCentral_diagonalizableKernel_iff`: when a subgroup of `T`
  is central.
* `TauCeti.SplitMaximalTorus.RootGroups.isCentralIsogeny_centralQuotientι`,
  `TauCeti.SplitMaximalTorus.RootGroups.isShortExact_centralQuotientι`: the projection is a central
  isogeny with kernel `Z`.
* `TauCeti.SplitMaximalTorus.RootGroups.reductiveCommHopfAlgPropertyOver_centralQuotient`: the
  quotient is reductive.

## References

* B. Conrad, *Reductive group schemes*, §3.3 and Theorem 6.1.16(1).
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

universe u v w v' w'

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R}

/-- A flat closed subgroup, with finitely generated ideal, is the whole group if its fibres over all
fields are. By Nakayama's lemma it is enough to look at the residue fields of `H`. -/
private theorem hopfIdeal_eq_bot_of_forall_field (J : HopfIdeal R H) (hJ : J.toIdeal.FG)
    [Module.Flat R (H ⧸ J.toIdeal)]
    (h : ∀ (k : Type u) [Field k] [Algebra R k], baseChangeHopfIdeal (K := k) J = ⊥) : J = ⊥ := by
  have : Module.Finite H J.toIdeal := Module.Finite.iff_fg.mpr hJ
  rw [← HopfIdeal.toIdeal_eq_bot_iff, ← Submodule.subsingleton_iff_eq_bot,
    Module.subsingleton_iff_forall_subsingleton_residueField_tensorProduct (R := H)]
  intro q
  let k := q.asIdeal.ResidueField
  have hJ : LinearMap.ker (Ideal.Quotient.mkₐ R J.toIdeal).toLinearMap =
      J.toIdeal.restrictScalars R := by
    ext x
    simp [Ideal.Quotient.eq_zero_iff_mem]
  have : Subsingleton (k ⊗[R] J.toIdeal.restrictScalars R) := by
    rw [← hJ]
    refine LinearMap.subsingleton_tensorProduct_ker (Ideal.Quotient.mkₐ_surjective R _)
      ((injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_)
    have hz' : z ∈ baseChangeHopfIdeal (K := k) J := (mem_baseChangeHopfIdeal_iff J z).mpr hz
    rwa [h k, HopfIdeal.mem_bot] at hz'
  exact ((TensorProduct.mapOfCompatibleSMul_surjective H R R k J.toIdeal).comp
    (((J.toIdeal.restrictScalarsEquiv R H).restrictScalars R).lTensor k).surjective).subsingleton

variable [Algebra.FiniteType R H] {r : ℕ} {T : SplitMaximalTorus R H r}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-! ### Central subgroups of the torus -/

section Central

variable [Algebra.Smooth R H] (D : T.RootGroups P)
  (hconn : ∀ (E : Type u) [Field E] [Algebra R E] [IsAlgClosed E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
  {X : Type u} [CommGroup X] (p : X →* Multiplicative (ULift.{u} (Fin r) →₀ ℤ))

include D hconn in
/-- Let `G` be a smooth affine group scheme with connected geometric fibres, and let `T = D(X)` be a
split maximal torus with a system of root groups. If the image of `p : Y → X` contains the roots,
then the kernel of `T → D(Y)` is central in `G`. -/
theorem isCentral_diagonalizableKernel (hp : ∀ i, .ofAdd (P.root i) ∈ p.range) :
    (T.coordinateMap.hom.diagonalizableKernel T.surjective p).IsCentral := by
  rw [BialgHom.diagonalizableKernel_def, ← BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral]
  have hs : Algebra.Smooth R (H ⧸ (BialgHom.centralizerHopfIdeal
      (T.coordinateMap.hom.diagonalizableKernelMap p)).toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (BialgHom.smoothCommHopfAlgProperty_quotient_centralizerHopfIdeal
        (H := FiniteTypeCommHopfAlgCat.of R H) _)
  refine hopfIdeal_eq_bot_of_forall_field _ (BialgHom.centralizerHopfIdeal_toIdeal_fg _)
    fun k _ _ ↦ ?_
  have := hconn (AlgebraicClosure k)
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := k) H)) :=
    connectedSpace_primeSpectrum_tensorProduct_of_tower R k (AlgebraicClosure k) H
  rw [BialgHom.baseChangeHopfIdeal_centralizerHopfIdeal,
    BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral _
      (LinearMap.lTensor_surjective k
        (g := (T.coordinateMap.hom.diagonalizableKernelMap p).toLinearMap)
        (T.coordinateMap.hom.diagonalizableKernelMap_surjective T.surjective p)),
    ← baseChangeHopfIdeal_kerOfSurjective, ← BialgHom.diagonalizableKernel_def,
    BialgHom.baseChangeHopfIdeal_diagonalizableKernel, BialgHom.diagonalizableKernel_def,
    ← BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral, BialgHom.diagonalizableKernelMap_def,
    BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff, QuotientGroup.ker_mk',
    ← hom_baseChange_coordinateMap]
  · refine (D.baseChange k).nontrivialAdjointWeights_subset_range_root.trans ?_
    rintro _ ⟨i, rfl⟩
    exact hp i
  · exact T.surjective
  · exact T.coordinateMap.hom.diagonalizableKernelMap_surjective T.surjective p

include D hconn in
/-- **The central subgroups `D(X ⧸ p(Y))` of a split maximal torus.** Let `G` be a smooth affine
group scheme with connected geometric fibres over a nonzero ring, and let `T = D(X)` be a split
maximal torus with a system of root groups. For a homomorphism `p : Y → X`, the kernel of
`T → D(Y)` is central in `G` exactly when `p(Y)` contains the roots. -/
theorem isCentral_diagonalizableKernel_iff [Nontrivial R] :
    (T.coordinateMap.hom.diagonalizableKernel T.surjective p).IsCentral ↔
      ∀ i, .ofAdd (P.root i) ∈ p.range :=
  ⟨fun h i ↦ T.coordinateMap.hom.mem_range_of_isNormal_diagonalizableKernel T.surjective p
    (D.hasConjugationWeight i) (D.rootHom_surjective i) h.isNormal,
    D.isCentral_diagonalizableKernel hconn p⟩

end Central

/-! ### The quotient attached to a morphism of root data -/

section Quotient

variable {ι' : Type v'} {Y' : Type w'} [AddCommGroup Y']
  {Q : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'}

variable (T) in
/-- The kernel of the homomorphism from the split maximal torus `T` to the split torus with the
characters of `Q`, for a morphism `Q → P` of root data. -/
noncomputable abbrev _root_.TauCeti.SplitMaximalTorus.torusKernel (φ : Q.Hom P) : HopfIdeal R H :=
  T.coordinateMap.hom.diagonalizableKernel T.surjective
    φ.weightMap.toAddMonoidHom.toMultiplicative

/-- An injective morphism of root data of the same rank has finite cokernel on characters. -/
private theorem finite_quotient_range_weightMap {φ : Q.Hom P}
    (hφ : Function.Injective φ.weightMap) :
    Finite (Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ⧸
      φ.weightMap.toAddMonoidHom.toMultiplicative.range) :=
  have : Finite ((ULift.{u} (Fin r) →₀ ℤ) ⧸ LinearMap.range φ.weightMap) :=
    (Submodule.finiteQuotient_iff _).mpr (LinearMap.finrank_range_of_inj hφ)
  -- The quotient of the multiplicative copy of the lattice is the quotient of the lattice.
  this

variable [Algebra.Smooth R H] (D : T.RootGroups P)
  (hconn : ∀ (E : Type u) [Field E] [Algebra R E] [IsAlgClosed E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))
  (φ : Q.Hom P) (hφ : Function.Injective φ.weightMap)

include D hconn in
/-- The kernel of the homomorphism of tori given by a morphism `Q → P` of root data is central,
because the roots of `P` are images of those of `Q`. -/
theorem isCentral_torusKernel : (T.torusKernel φ).IsCentral :=
  D.isCentral_diagonalizableKernel hconn _ fun i ↦
    ⟨.ofAdd (Q.root (φ.indexEquiv.symm i)), congrArg Multiplicative.ofAdd <| by
      simpa using φ.root_weightMap_apply Q P (φ.indexEquiv.symm i)⟩

/-- **The central quotient of a split group attached to a morphism of root data.** Let `G` be a
smooth affine group scheme over `R` with connected geometric fibres, and let `T` be a split maximal
torus with a system of root groups for `P`. Let `φ` be a morphism of root data from `Q` to `P` that
is injective on characters. Then `G' = G ⧸ Z`, for `Z` the kernel of the homomorphism of tori
given by `φ`. It is a split group with root datum `Q` (`centralQuotientTorus`,
`centralQuotientRootGroups`). -/
noncomputable def centralQuotient : FiniteTypeCommHopfAlgCat.{u, u} R :=
  ⟨coinvariants (D.isCentral_torusKernel hconn φ).isNormal,
    have := finite_quotient_range_weightMap hφ
    have : Algebra.FinitePresentation R (T.torusKernel φ).coinvariants := inferInstance
    inferInstanceAs (Algebra.FiniteType R (T.torusKernel φ).coinvariants)⟩

/-- The projection of `G` onto its central quotient, on coordinate algebras. -/
noncomputable def centralQuotientι : (D.centralQuotient hconn φ hφ).obj ⟶ H :=
  coinvariantsι (D.isCentral_torusKernel hconn φ).isNormal

/-- **The projection onto the central quotient is a central isogeny.** -/
theorem isCentralIsogeny_centralQuotientι : IsCentralIsogeny (D.centralQuotientι hconn φ hφ) :=
  have := finite_quotient_range_weightMap hφ
  isCentralIsogeny_coinvariantsι_of_finite (D.isCentral_torusKernel hconn φ)

/-- The kernel of the projection onto the central quotient is the kernel of the homomorphism of
tori. -/
@[simp]
theorem kernelHopfIdeal_centralQuotientι :
    kernelHopfIdeal (D.centralQuotientι hconn φ hφ) = T.torusKernel φ :=
  have := finite_quotient_range_weightMap hφ
  kernelHopfIdeal_coinvariantsι_of_finite (D.isCentral_torusKernel hconn φ).isNormal

/-- **The sequence `1 → Z → G → G' → 1` is exact**, for the diagonalizable group `Z` with character
group the cokernel of `φ`. -/
theorem isShortExact_centralQuotientι :
    IsShortExact (D.centralQuotientι hconn φ hφ) (_root_.CommHopfAlgCat.ofHom
      (T.coordinateMap.hom.diagonalizableKernelMap
        φ.weightMap.toAddMonoidHom.toMultiplicative)) :=
  have := finite_quotient_range_weightMap hφ
  T.coordinateMap.hom.isShortExact_coinvariantsι_diagonalizableKernelMap T.surjective _
    (D.isCentral_torusKernel hconn φ).isNormal

/-- The central quotient of a smooth group is smooth, although the kernel need not be. -/
instance algebraSmooth_centralQuotient : Algebra.Smooth R (D.centralQuotient hconn φ hφ) :=
  (D.isCentralIsogeny_centralQuotientι hconn φ hφ).isIsogeny.algebraSmooth

/-- The geometric fibres of the central quotient are connected. -/
theorem connectedSpace_tensorProduct_centralQuotient (E : Type u) [Field E] [Algebra R E]
    [IsAlgClosed E] : ConnectedSpace (PrimeSpectrum (E ⊗[R] D.centralQuotient hconn φ hφ)) :=
  have := hconn E
  (D.isCentralIsogeny_centralQuotientι hconn φ hφ).isIsogeny.connectedSpace_tensorProduct E

/-- The closed immersion of the torus with the characters of `Q` into the central quotient. -/
private noncomputable def centralQuotientTorusMap : (D.centralQuotient hconn φ hφ).obj ⟶
    (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj :=
  T.coordinateMap.hom.quotientDiagonalizableMap T.surjective
    φ.weightMap.toAddMonoidHom.toMultiplicative hφ (D.isCentral_torusKernel hconn φ).isNormal

private theorem centralQuotientTorusMap_surjective :
    Function.Surjective (D.centralQuotientTorusMap hconn φ hφ).hom :=
  T.coordinateMap.hom.quotientDiagonalizableMap_surjective T.surjective _ hφ
    (D.isCentral_torusKernel hconn φ).isNormal

private theorem mapDomainBialgHom_comp_centralQuotientTorusMap :
    (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
      (D.centralQuotientTorusMap hconn φ hφ).hom =
        T.coordinateMap.hom.comp (D.centralQuotientι hconn φ hφ).hom :=
  congrArg (·.hom) <| T.coordinateMap.hom.quotientDiagonalizableMap_comp_mapDomainBialgHom
    T.surjective φ.weightMap.toAddMonoidHom.toMultiplicative hφ
      (D.isCentral_torusKernel hconn φ).isNormal

/-- **The split maximal torus of the central quotient**: the image of `T`, with the characters of
`Q`. -/
noncomputable def centralQuotientTorus :
    SplitMaximalTorus R (D.centralQuotient hconn φ hφ).obj r :=
  D.splitMaximalTorusOfIsogeny (D.isCentralIsogeny_centralQuotientι hconn φ hφ).isIsogeny hconn
    (D.centralQuotientTorusMap hconn φ hφ)
    (D.centralQuotientTorusMap_surjective hconn φ hφ)
    φ.weightMap.toAddMonoidHom.toMultiplicative
    (D.mapDomainBialgHom_comp_centralQuotientTorusMap hconn φ hφ)

/-- The projection onto the central quotient restricts to the homomorphism of tori given by `φ`. -/
theorem mapDomainBialgHom_comp_centralQuotientTorus_coordinateMap :
    (MonoidAlgebra.mapDomainBialgHom R φ.weightMap.toAddMonoidHom.toMultiplicative).comp
      (D.centralQuotientTorus hconn φ hφ).coordinateMap.hom =
        T.coordinateMap.hom.comp (D.centralQuotientι hconn φ hφ).hom := by
  rw [centralQuotientTorus, splitMaximalTorusOfIsogeny_coordinateMap]
  exact D.mapDomainBialgHom_comp_centralQuotientTorusMap hconn φ hφ

/-- **The root groups of the central quotient**, for the root datum `Q`: the images of those of
`G`. -/
noncomputable def centralQuotientRootGroups : (D.centralQuotientTorus hconn φ hφ).RootGroups Q :=
  D.ofCentralIsogeny (D.isCentralIsogeny_centralQuotientι hconn φ hφ) hconn φ
    (D.mapDomainBialgHom_comp_centralQuotientTorus_coordinateMap hconn φ hφ)

/-- The root groups of the central quotient are those of `G`, followed by the projection. -/
@[simp]
theorem centralQuotientRootGroups_rootHom (i : ι') :
    (D.centralQuotientRootGroups hconn φ hφ).rootHom i =
      D.centralQuotientι hconn φ hφ ≫ D.rootHom (φ.indexEquiv i) :=
  D.ofCentralIsogeny_rootHom _ hconn φ _ i

/-- On points, the root groups of the central quotient are the images of those of `G`. -/
@[simp]
theorem centralQuotientRootGroups_rootPoints {A : Type*} [CommRing A] [Algebra R A] (i : ι')
    (a : Multiplicative A) :
    (D.centralQuotientRootGroups hconn φ hφ).rootPoints i a =
      (D.centralQuotientι hconn φ hφ).hom.mapDomain (D.rootPoints (φ.indexEquiv i) a) :=
  D.ofCentralIsogeny_rootPoints _ hconn φ _ i a

/-- **The central quotient is reductive** if the root datum is reduced. -/
theorem reductiveCommHopfAlgPropertyOver_centralQuotient [P.IsReduced] :
    reductiveCommHopfAlgPropertyOver R (D.centralQuotient hconn φ hφ) := by
  have := φ.isReduced_source
  refine (D.centralQuotientRootGroups hconn φ hφ).reductiveCommHopfAlgPropertyOver_iff.mpr
    ⟨inferInstance, fun k _ _ _ ↦ ?_⟩
  have : ConnectedSpace (PrimeSpectrum
      (CommHopfAlgCat.baseChange (K := k) (D.centralQuotient hconn φ hφ).obj)) :=
    D.connectedSpace_tensorProduct_centralQuotient hconn φ hφ k
  exact .of_connectedSpace k _

end Quotient

end TauCeti.SplitMaximalTorus.RootGroups
