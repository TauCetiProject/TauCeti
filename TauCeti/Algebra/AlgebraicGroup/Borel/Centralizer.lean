/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normal
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Conjugation
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Normal
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Coordinate
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normalizer
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SeparablyClosed
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Representation.ExteriorStabilizer.Character
import TauCeti.Algebra.AlgebraicGroup.Representation.StableLine
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Character
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Borel subgroups and the centralizer of a maximal torus

Let `G` be a smooth connected affine group over an algebraically closed field `k` of any
characteristic, and let `T` be a maximal torus of `G`. This file proves that the centralizer `Z(T)`
is smooth, connected and solvable, and that it lies in every Borel subgroup containing `T`.

The main step is that a connected group `G` with a central maximal torus `T` is its own Borel
subgroup. Let `B` be a Borel subgroup of `G`; it contains `T`. By Chevalley's theorem `B` is the
stabilizer of a line `L` in a representation of `G`, on which it acts through a character `θ`. Since
`T` is central, a positive power of `θ|_T` extends to a character `χ` of `G`. Characters of `B` are
determined by their restrictions to `T`, so `χ|_B` is a power of `θ`. As every function on `G/B` is
constant, `G` stabilizes `L`
(`Submodule.stabilizerHopfIdeal_span_singleton_eq_bot_of_coinvariants_eq_bot`). Hence `B = G`.

The centralizer `Z(T)` is the dynamic Levi subgroup `Z(ψ)` of a regular cocharacter `ψ` of `T`, so
it is smooth and connected, and `T` is a central maximal torus in it. Some Borel subgroup of `G`
then contains `Z(ψ)` and `U(ψ)`, hence `P(ψ)`. The normalizer of `T` permutes transitively the Borel
subgroups containing `T`, and it permutes the regular cocharacters, so every Borel subgroup
containing `T` contains `P(ψ)` for some regular `ψ`. In a reductive group in characteristic zero
`P(ψ)` is itself a Borel subgroup, so the two are equal.

Hopf ideals reverse inclusion: `B ≤ I` says that the subgroup cut out by `B` contains the one cut
out by `I`, and `B = ⊥` says that it is the whole group.

## Main declarations

* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_bot_of_isMaximalTorus_of_isNormal`: a connected group
  with a normal maximal torus is its own Borel subgroup.
* `TauCeti.SplitMaximalTorus.isBorelCandidate_centralizerHopfIdeal`: the centralizer of a maximal
  torus is smooth, connected and solvable;
  `TauCeti.HopfIdeal.IsMaximalTorus.isBorelCandidate_centralizerHopfIdeal` is the same statement
  for a maximal torus given by its defining ideal.
* `TauCeti.SplitMaximalTorus.exists_le_parabolicDefiningHopfIdeal_cocharacter`: a Borel subgroup
  containing `T` contains `P(ψ)` for some regular cocharacter `ψ` of `T`.
* `TauCeti.HopfIdeal.IsParabolicOverAlgClosed.exists_le_parabolicDefiningHopfIdeal`: each parabolic
  subgroup of a smooth connected affine group contains `P(λ)` for some cocharacter `λ`.
* `TauCeti.SplitMaximalTorus.le_centralizerHopfIdeal_of_isBorelOverAlgClosed`: a Borel subgroup
  containing `T` contains `Z(T)`.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_eq_parabolicDefiningHopfIdeal_cocharacter`: in a
  reductive group in characteristic zero, every Borel subgroup containing `T` is `P(ψ)` for some
  regular `ψ`.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_eq_parabolicDefiningHopfIdeal`: in a reductive
  group in characteristic zero, every Borel subgroup is `P(l)` for a cocharacter `l` with
  commutative centralizer.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_eq_parabolicDefiningHopfIdeal_of_surjective`: the
  same for a maximal torus with an arbitrary parametrization `D(X) → G`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§11.7, 11.12 and 11.15.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §§21.4 and 22.3.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

public section

open CategoryTheory TauCeti.Cocharacter

namespace TauCeti

universe u

namespace HopfIdeal

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **A character of a Borel subgroup has a power extending to the group when the maximal torus is
central.** Let `J` cut out a maximal torus of `G` that is central in `G` and contained in the smooth
connected solvable subgroup cut out by `B`. Then every character `θ` of that subgroup has a positive
power that is the restriction of a character of `G`. -/
private theorem IsBorelCandidate.exists_mapGroupLike_eq_pow [IsAlgClosed k] {B J : HopfIdeal k G}
    (hB : IsBorelCandidate k G B) (hJ : IsMaximalTorus k G.obj J) (hc : J.IsCentral) (hBJ : B ≤ J)
    (θ : GroupLike k (G ⧸ B.toIdeal)) :
    ∃ n, 0 < n ∧ ∃ χ : GroupLike k G,
      (Bialgebra.Quotient.mkBialgHom B.toIdeal).mapGroupLike χ = θ ^ n := by
  let q := Bialgebra.Quotient.mkBialgHom (R := k) B.toIdeal
  let r := Bialgebra.Quotient.mkBialgHom (R := k) (J.map q).toIdeal
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient G B) :=
    isReduced_of_smoothCommHopfAlgProperty hB.smooth
  have : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient G B)) :=
    hB.geometricallyConnected.connectedSpace
  have hJB : IsMaximalTorus k (FiniteTypeCommHopfAlgCat.quotient G B).obj (J.map q) :=
    hJ.map_of_le (H := G) hBJ
  have hrq : Function.Surjective (r.comp q) := by
    rw [BialgHom.coe_comp]
    exact (Bialgebra.Quotient.mkBialgHom_surjective _).comp
      (Bialgebra.Quotient.mkBialgHom_surjective _)
  have hker : kerOfSurjective (r.comp q) hrq = J := by
    conv_rhs => rw [← comapOfSurjective_map_mkBialgHom hBJ]
    ext x
    rw [mem_kerOfSurjective, mem_comapOfSurjective, BialgHom.comp_apply,
      Bialgebra.Quotient.mkBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem, mem_toIdeal]
  -- Extend a power of the restriction of `θ` to the torus, on which characters of `B` are
  -- determined.
  have hspan := (DiagonalizableGroup.groupLikeSpannedProperty_iff k _).mp
    hJB.torus.multiplicativeType.groupLikeSpanned
  obtain ⟨n, hn, χ, hχ⟩ := (r.comp q).exists_mapGroupLike_eq_pow hrq (by rwa [hker])
    (by simpa using congr(($hspan).toSubmodule)) (r.mapGroupLike θ)
  refine ⟨n, hn, χ, hJB.mapGroupLike_mkQuotient_injective ?_⟩
  rw [CommHopfAlgCat.hom_mkQuotient, map_pow]
  rwa [BialgHom.mapGroupLike_comp] at hχ

attribute [local instance] Comodule.exteriorPower

/-- **A connected group with a normal maximal torus is its own Borel subgroup.** Let `G` be a
reduced connected affine group of finite type over an algebraically closed field, and suppose that
some maximal torus of `G`, cut out by `J`, is normal. Then every Borel subgroup of `G` is equal to
`G`; in particular `G` is solvable. -/
theorem IsBorelOverAlgClosed.eq_bot_of_isMaximalTorus_of_isNormal
    [IsReduced G] [ConnectedSpace (PrimeSpectrum G)] {B J : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B) (hJ : IsMaximalTorus k G.obj J) (hN : J.IsNormal) :
    B = ⊥ := by
  -- The torus is central, and it is contained in `B`.
  obtain ⟨_, hBmin⟩ := (isBorelOverAlgClosed_iff k G B).mp hB
  obtain ⟨T, hT⟩ := hJ.exists_splitMaximalTorus
  rw [T.definingIdeal_eq_kerOfSurjective] at hT
  rw [← hT] at hJ hN
  have hc := BialgHom.isCentral_kerOfSurjective_of_isNormal _ T.surjective hN
  have hcand := torusCommHopfAlgProperty.isBorelCandidate (H := G) hJ.torus
  have hBT : B ≤ kerOfSurjective T.coordinateMap.hom T.surjective :=
    (hcand.isSolvableRadicalCandidate_of_isNormal hN).le_of_minimal_isBorelCandidate hBmin
  -- By Chevalley's theorem `B` is the stabilizer of a line `L` in a representation of `G`.
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing k G
  obtain ⟨V, n, hV, L, hL, ⟨θ, hθ, -⟩, hstab⟩ :=
    B.exists_finite_subcomodule_exteriorPower_line_stabilizer (H := G.obj)
      (IsNoetherian.noetherian _)
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  have : Module.Finite k V := hV
  obtain ⟨v, hvL, hv0⟩ := (Submodule.ne_bot_iff _).mp
    (Submodule.isAtom_iff_finrank_eq_one.mpr hL).ne_bot
  have hLv : L = k ∙ v := eq_span_singleton_of_mem_of_finrank_eq_one hL hvL hv0
  obtain ⟨m, hm, χ, hχ⟩ := hBmin.prop.exists_mapGroupLike_eq_pow hJ hc hBT θ
  -- `B` acts on the line `L = k ∙ v` through `θ`, a power of which extends to `G`.
  have hbot := Submodule.stabilizerHopfIdeal_span_singleton_eq_bot_of_coinvariants_eq_bot
    (hB.coinvariants_eq_bot_of_le le_rfl) (hθ hvL) hm.ne' hχ
  rw [← hLv] at hbot
  refine le_bot_iff.mp ((le_iff_forall_quotientPointsSubgroup_le _ _).mpr fun A g _ ↦ ?_)
  refine (hstab A g).mpr ((L.stabilizerHopfIdeal_le_ker_iff g).mp ?_)
  rw [hbot, bot_toIdeal]
  exact bot_le

end HopfIdeal

namespace SplitMaximalTorus

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **The centralizer of a maximal torus is smooth, connected and solvable.** Here `T` is a maximal
torus of a smooth connected affine group over an algebraically closed field of any characteristic.
The centralizer `Z(T)` is in fact its own Borel subgroup, since `T` is central in it. -/
theorem isBorelCandidate_centralizerHopfIdeal [IsAlgClosed k] (T : SplitMaximalTorus k H r) :
    HopfIdeal.IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k H)
      T.coordinateMap.hom.centralizerHopfIdeal := by
  -- `Z(T)` is the centralizer of a regular cocharacter, so it is smooth and connected.
  obtain ⟨ψ, hψ⟩ := T.coordinateMap.hom.exists_forall_nontrivialAdjointWeights_pairing_ne_zero
  rw [← BialgHom.leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal hψ]
  let G := FiniteTypeCommHopfAlgCat.of k H
  let π := T.coordinateMap.hom
  let Z : HopfIdeal k G := leviDefiningHopfIdeal (π.cocharacter ψ)
  let Q := FiniteTypeCommHopfAlgCat.quotient G Z
  have hZT : Z ≤ T.definingIdeal := T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ
  have : IsReduced Q := isReduced_of_smoothCommHopfAlgProperty
    ((π.cocharacter ψ).smoothCommHopfAlgProperty_quotient_leviDefiningHopfIdeal (H := G))
  have : ConnectedSpace (PrimeSpectrum Q) :=
    (π.cocharacter ψ).geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal
      |>.connectedSpace
  -- The torus `T` is a normal maximal torus of `Z(T)`.
  have hTZ := HopfIdeal.IsMaximalTorus.map_of_le (H := G) T.isMaximalTorus_definingIdeal hZT
  have hN := HopfIdeal.isNormal_map_of_normalizer_le (H := H) <|
    (π.normalizerHopfIdeal_eq_normalizer T.surjective).ge.trans <|
      (π.normalizerHopfIdeal_le_centralizerHopfIdeal T.surjective).trans
        (BialgHom.leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal hψ).ge
  obtain ⟨B, -, hB⟩ := hTZ.exists_isBorelOverAlgClosed_le (H := Q)
  rw [← T.definingIdeal_eq_kerOfSurjective] at hN
  have hbot := hB.eq_bot_of_isMaximalTorus_of_isNormal hTZ hN
  have hmk : FiniteTypeCommHopfAlgCat.toBialgHom (FiniteTypeCommHopfAlgCat.mkQuotient G Z) =
      Bialgebra.Quotient.mkBialgHom Z.toIdeal := CommHopfAlgCat.hom_mkQuotient G.obj Z
  have h := (HopfIdeal.isBorelCandidate_comapOfSurjective_iff
    (FiniteTypeCommHopfAlgCat.mkQuotient G Z)
    (by rw [hmk]; exact Bialgebra.Quotient.mkBialgHom_surjective Z.toIdeal) ⊥).mpr
      (hbot ▸ ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).2.prop)
  simpa only [HopfIdeal.comapOfSurjective_bot, hmk, HopfIdeal.kerOfSurjective_mkBialgHom] using h

/-- **Every Borel subgroup containing a maximal torus contains a regular dynamic parabolic
subgroup.** Let `B` be a Borel subgroup of a smooth connected affine group over an algebraically
closed field, containing the maximal torus `T`. Then `B` contains `P(ψ)` for a cocharacter `ψ` of
`T` with `⟨α, ψ⟩ ≠ 0` for every nontrivial weight `α` of `T` on the Lie algebra. The inclusion can
be strict when the group is not reductive. -/
theorem exists_le_parabolicDefiningHopfIdeal_cocharacter {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (T : SplitMaximalTorus k H r) (hBT : B ≤ T.definingIdeal) :
    ∃ ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
        DiagonalizableGroup.pairing α ψ ≠ 0) ∧
      B ≤ parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  obtain ⟨φ, hφ⟩ := T.coordinateMap.hom.exists_forall_nontrivialAdjointWeights_pairing_ne_zero
  -- Some Borel subgroup `C` contains `Z(φ)` and `U(φ)`, hence `P(φ)`.
  have hZ := T.isBorelCandidate_centralizerHopfIdeal
  rw [← BialgHom.leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal hφ] at hZ
  obtain ⟨C, hC, hCZ, hCU⟩ := hZ.exists_isBorelOverAlgClosed_le_unipotentDefiningHopfIdeal
    (H := FiniteTypeCommHopfAlgCat.of k H) _
    (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _)
  have hCP := BialgHom.le_parabolicDefiningHopfIdeal_iff.mpr ⟨hCZ, hCU⟩
  -- The normalizer of `T` carries `C` to `B`, and the regular `φ` to another regular one.
  obtain ⟨n, hn, rfl⟩ := T.isMaximalTorus_definingIdeal.exists_mem_stabilizer_conjugate_eq
    (H := FiniteTypeCommHopfAlgCat.of k H) hC hB
    (hCZ.trans (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal φ)) hBT
  lift n to BialgHom.normalizerPoints T.coordinateMap.hom T.surjective using
    (BialgHom.mem_normalizerPoints _ T.surjective n).mpr
      (T.definingIdeal_eq_kerOfSurjective ▸ MulAction.mem_stabilizer_iff.mp hn) with g
  refine ⟨φ.comp (BialgHom.normalizerCharacterHom _ T.surjective g⁻¹).toMonoidHom, ?_,
    (HopfIdeal.conjugate_mono _ hCP).trans
      (BialgHom.conjugate_parabolicDefiningHopfIdeal_cocharacter _ T.surjective g φ).le⟩
  exact BialgHom.pairing_comp_ne_zero_of_mem_weylGroup _ T.surjective
    ((BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq ..).mpr ⟨g⁻¹, rfl⟩) hφ

/-- **Every Borel subgroup containing a maximal torus contains its centralizer.** -/
theorem le_centralizerHopfIdeal_of_isBorelOverAlgClosed {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (T : SplitMaximalTorus k H r) (hBT : B ≤ T.definingIdeal) :
    B ≤ T.coordinateMap.hom.centralizerHopfIdeal := by
  obtain ⟨ψ, hψ, hB⟩ := T.exists_le_parabolicDefiningHopfIdeal_cocharacter hB hBT
  rw [← BialgHom.leviDefiningHopfIdeal_cocharacter_eq_centralizerHopfIdeal hψ]
  exact hB.trans (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _)

end SplitMaximalTorus

/-- **The centralizer of a maximal torus is smooth, connected and solvable**, for a maximal torus of
a smooth connected affine group over an algebraically closed field given by its defining ideal. -/
theorem HopfIdeal.IsMaximalTorus.isBorelCandidate_centralizerHopfIdeal {k : Type u} [Field k]
    [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] {I : HopfIdeal k H} (hI : IsMaximalTorus k H.obj I) :
    IsBorelCandidate k H (BialgHom.centralizerHopfIdeal
      (Bialgebra.Quotient.mkBialgHom I.toIdeal : H →ₐc[k] H ⧸ I.toIdeal)) := by
  obtain ⟨T, hT⟩ := hI.exists_splitMaximalTorus
  rw [BialgHom.centralizerHopfIdeal_mkBialgHom_of_kerOfSurjective_eq
    (T.definingIdeal_eq_kerOfSurjective.symm.trans hT)]
  exact T.isBorelCandidate_centralizerHopfIdeal

/-- **Parabolic subgroups contain dynamic ones.** A parabolic subgroup of a smooth connected affine
group contains `P(l)` for some cocharacter `l`. The characteristic is arbitrary and the group need
not be reductive. -/
theorem HopfIdeal.IsParabolicOverAlgClosed.exists_le_parabolicDefiningHopfIdeal
    {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H.obj}
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (hI : HopfIdeal.IsParabolicOverAlgClosed k H I) :
    ∃ l : H →ₐc[k] LaurentPolynomial k, I ≤ parabolicDefiningHopfIdeal l := by
  have := hI.isAlgClosed
  obtain ⟨B, hB, hIB⟩ := hI.exists_le_isBorelOverAlgClosed
  obtain ⟨J, hBJ, hJ⟩ := hB.exists_isMaximalTorus_ge
  obtain ⟨T, hT⟩ := hJ.exists_splitMaximalTorus
  obtain ⟨ψ, -, h⟩ := T.exists_le_parabolicDefiningHopfIdeal_cocharacter hB (hT.symm ▸ hBJ)
  exact ⟨_, hIB.trans h⟩

/-- **Every Borel subgroup containing a maximal torus is dynamic.** In a reductive group over an
algebraically closed field of characteristic zero, a Borel subgroup `B` containing the split maximal
torus `T` is `P(ψ)` for a cocharacter `ψ` of `T` with `⟨α, ψ⟩ ≠ 0` for every root `α`. -/
theorem HopfIdeal.IsBorelOverAlgClosed.exists_eq_parabolicDefiningHopfIdeal_cocharacter
    {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
    {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (hBT : B ≤ T.definingIdeal) :
    ∃ ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      (∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
        DiagonalizableGroup.pairing α ψ ≠ 0) ∧
      B = parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) := by
  obtain ⟨_, hBmin⟩ := (isBorelOverAlgClosed_iff ..).mp hB
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  obtain ⟨ψ, hψ, hle⟩ := T.exists_le_parabolicDefiningHopfIdeal_cocharacter hB hBT
  -- `P(ψ)` is a Borel subgroup contained in `B`, so it is `B` by maximality.
  have hP := ((isBorelOverAlgClosed_iff ..).mp
    (T.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hH hψ)).2
  exact ⟨ψ, hψ, hle.antisymm (hP.le_of_le hBmin.prop hle)⟩

/-- **Every Borel subgroup of a reductive group is dynamic.** Over an algebraically closed field of
characteristic zero, a Borel subgroup of a reductive group is `P(l)` for a cocharacter `l` whose
centralizer `Z(l)` is commutative. -/
theorem HopfIdeal.IsBorelOverAlgClosed.exists_eq_parabolicDefiningHopfIdeal {k : Type u}
    [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {B : HopfIdeal k H}
    (hB : IsBorelOverAlgClosed k H B) (hH : reductiveCommHopfAlgProperty k H) :
    ∃ l : H →ₐc[k] LaurentPolynomial k, B = parabolicDefiningHopfIdeal l ∧
      Coalgebra.IsCocomm k (CommHopfAlgCat.quotient H.obj (leviDefiningHopfIdeal l)) := by
  have := ((isBorelOverAlgClosed_iff ..).mp hB).1
  obtain ⟨J, hBJ, hJ⟩ := hB.exists_isMaximalTorus_ge
  obtain ⟨T, hT⟩ := hJ.exists_splitMaximalTorus
  obtain ⟨ψ, hψ, hBψ⟩ :=
    hB.exists_eq_parabolicDefiningHopfIdeal_cocharacter hH T (hBJ.trans hT.ge)
  refine ⟨T.coordinateMap.hom.cocharacter ψ, hBψ, ?_⟩
  rw [T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH hψ]
  exact (T.splitTorus_quotient.torus k _).isCocomm

/-- **Every Borel subgroup containing a maximal torus is dynamic**, for a maximal torus given by any
closed immersion `D(X) → G` with coordinate map `π`. In a reductive group over an algebraically
closed field of characteristic zero, a Borel subgroup `B` containing the maximal torus `T = D(X)` is
`P(ψ)` for a cocharacter `ψ` of `T` with `⟨α, ψ⟩ ≠ 0` for every root `α`. -/
theorem HopfIdeal.IsBorelOverAlgClosed.exists_eq_parabolicDefiningHopfIdeal_of_surjective
    {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) {X : Type u}
    [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} (hπ : Function.Surjective π)
    {T : HopfIdeal k H} (hT : HopfIdeal.IsMaximalTorus k H T)
    (hπT : HopfIdeal.kerOfSurjective π hπ = T) (hBT : B ≤ T) :
    ∃ ψ : X →* Multiplicative ℤ,
      (∀ α ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing α ψ ≠ 0) ∧
      B = Cocharacter.parabolicDefiningHopfIdeal (π.cocharacter ψ) := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  obtain ⟨S, hS⟩ := hT.exists_splitMaximalTorus
  obtain ⟨u, hu⟩ := BialgHom.exists_domCongrBialgEquiv_comp_eq hπ S.surjective
    (hπT.trans <| hS.symm.trans S.definingIdeal_eq_kerOfSurjective)
  obtain ⟨ψ, hψ, hP⟩ := hB.exists_eq_parabolicDefiningHopfIdeal_cocharacter hH S (hBT.trans hS.ge)
  refine ⟨ψ.comp u.toMonoidHom, fun α hα ↦ ?_, hP.trans ?_⟩
  · have h := hψ (u α) (by
      rw [← hu, (BialgHom.isConjugationEquiv_domCongr
        _ _).apply_mem_nontrivialAdjointWeights_iff]
      exact hα)
    rwa [DiagonalizableGroup.pairing_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ← DiagonalizableGroup.pairing_def]
  · congr 1
    have h : S.coordinateMap.hom.comp (.id k H) =
        (MonoidAlgebra.mapDomainBialgHom k u.toMonoidHom).comp π := by
      rw [BialgHom.comp_id, ← hu, MonoidAlgebra.domCongrBialgEquiv_toBialgHom]
    rw [← BialgHom.cocharacter_comp_of_comp_eq _ h, BialgHom.comp_id]

end TauCeti
