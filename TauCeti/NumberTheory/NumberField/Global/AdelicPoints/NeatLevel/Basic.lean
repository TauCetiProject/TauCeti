/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Arithmetic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Neat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality

/-!
# Neat levels

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`
and let `L` be a field over `K`, in the intended use `ℂ` through an embedding `K → ℂ`, or an
algebraic closure of `K`. A level `U ≤ G(𝔸_{K,f})` is **neat** (`TauCeti.AdelicPoints.IsNeatLevel`)
when every arithmetic group `Γ_{x,U} = G(K) ∩ x U x⁻¹` of the level
(`TauCeti.AdelicPoints.levelArithmetic`) consists of neat points
(`TauCeti.HopfAlgebra.IsNeatPoint`) over `L`: on every finite-dimensional representation of `G`,
the eigenvalues in `L` of each `γ ∈ Γ_{x,U}` generate a torsion-free subgroup of `Lˣ`. All
`x ∈ G(𝔸_{K,f})` are quantified over, not just `x = 1`, so that the part of the level quotient
`G(K)\G(𝔸_K)/K_∞U` over every double coset `G(K) x U` is a quotient by a neat group.

Neatness passes to smaller levels (`TauCeti.AdelicPoints.IsNeatLevel.mono`) and to conjugate
levels (`TauCeti.AdelicPoints.isNeatLevel_map_conj_iff`), since conjugating the level only moves
`x`. Over an algebraically closed field of characteristic zero and for `G` of finite type, a neat
point of finite order is the identity, so the arithmetic groups of a neat level are torsion free
(`TauCeti.AdelicPoints.IsNeatLevel.isMulTorsionFree`), the property for which neat levels are
introduced. For a group all of whose rational points are
unipotent, such as `𝔾ₐ`, every level is neat
(`TauCeti.AdelicPoints.isNeatLevel_of_forall_isUnipotentPoint`).

Neatness of a level follows from the stronger adelic neatness of all its elements
(`TauCeti.AdelicPoints.IsAdelicallyNeatSubgroup.isNeatLevel`), measured on a faithful
representation. In particular a level whose components at one finite place act neatly is neat
(`TauCeti.AdelicPoints.isNeatLevel_of_isNeat_closureLocalProjection`). Through adelic neatness,
congruences at two places of distinct residue characteristics force neatness: if the components of
`U` at finite places `v` and `v'` act, in suitable bases, through subgroups of `GLₙ(𝒪_v)` and
`GL_{n'}(𝒪_{v'})` whose reductions are a `q`-group and a `q'`-group for the residue characteristics
`q ≠ q'` of `v` and `v'`, as for pro-`q` and pro-`q'` groups, then `U` is neat
(`TauCeti.AdelicPoints.isNeatLevel_of_isPGroup`). For `GLₙ` in its standard representation this
applies to levels whose components at `v` and `v'` lie in the pro-`v` and pro-`v'` Iwahori subgroups
(`TauCeti.AdelicPoints.isNeatLevel_of_mem_upperUnitriangularCongruenceSubgroup`). One such place
does not suffice: `(1, 1; -3, -2) ∈ GL₂(ℤ)` is upper unitriangular modulo `3` and has order `3`.

## Main declarations

* `TauCeti.AdelicPoints.IsNeatLevel`: every `Γ_{x,U}` consists of neat points.
* `TauCeti.AdelicPoints.IsNeatLevel.mono`: a subgroup of a neat level is a neat level.
* `TauCeti.AdelicPoints.isNeatLevel_bot`: the trivial level is neat.
* `TauCeti.AdelicPoints.IsNeatLevel.of_isAlgClosed`: a level neat over one algebraically closed
  field is neat over every field.
* `TauCeti.AdelicPoints.isNeatLevel_map_conj_iff`: a conjugate `y U y⁻¹` is a neat level exactly
  when `U` is.
* `TauCeti.AdelicPoints.IsNeatLevel.eq_one_of_isOfFinOrder`,
  `TauCeti.AdelicPoints.IsNeatLevel.isMulTorsionFree`: the arithmetic groups of a neat level are
  torsion free.
* `TauCeti.AdelicPoints.IsNeatLevel.mapDomain_eq_one_of_isOfFinOrder`: under any homomorphism of
  affine groups, an element of such a group with image of finite order has trivial image.
* `TauCeti.AdelicPoints.isNeatLevel_of_forall_isUnipotentPoint`: every level of a group with only
  unipotent rational points is neat.
* `TauCeti.AdelicPoints.IsAdelicallyNeatSubgroup.isNeatLevel`: a level all of whose elements are
  adelically neat on a faithful representation is neat.
* `TauCeti.AdelicPoints.isNeatLevel_of_isNeat_closureLocalProjection`: a level whose components at
  one place act neatly on a faithful representation is neat.
* `TauCeti.AdelicPoints.isNeatLevel_of_isPGroup`: a level acting at two places through a
  `q`-group and a `q'`-group modulo congruences, for primes `q ≠ q'`, is neat.
* `TauCeti.AdelicPoints.isNeatLevel_of_mem_upperUnitriangularCongruenceSubgroup`: a level of
  `GLₙ` with components in pro-`v` Iwahori subgroups at two places of distinct residue
  characteristics is neat.

## References

* P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze,
  R. Taylor and J. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  §6.5.1, Lemma 6.5.2 and its proof.
* A. Borel, *Introduction aux groupes arithmétiques*, §17.1.
* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §3, p. 34 and
  §5, p. 58.
-/

public section

namespace TauCeti.AdelicPoints

open TauCeti.HopfAlgebra

section Semiring

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H] (L : Type*) [Field L] [Algebra K L]

/-- A level `U ≤ G(𝔸_{K,f})` is **neat** over the field `L` when, for every finite adelic point
`x`, every rational point of `Γ_{x,U} = G(K) ∩ x U x⁻¹` is a neat point over `L`: its eigenvalues in
`L` on every finite-dimensional representation generate a torsion-free subgroup of `Lˣ`. -/
def IsNeatLevel (U : Subgroup (FiniteAdelicPoints R K H)) : Prop :=
  ∀ x : FiniteAdelicPoints R K H, ∀ γ ∈ levelArithmetic x U,
    IsNeatPoint (AlgHom.mapValue (Algebra.ofId K L) γ)

variable {L}

/-- Unfolding `TauCeti.AdelicPoints.IsNeatLevel`. -/
theorem isNeatLevel_iff {U : Subgroup (FiniteAdelicPoints R K H)} :
    IsNeatLevel L U ↔ ∀ x : FiniteAdelicPoints R K H, ∀ γ ∈ levelArithmetic x U,
      IsNeatPoint (AlgHom.mapValue (Algebra.ofId K L) γ) :=
  Iff.rfl

/-- **Smaller levels of a neat level are neat.** No compactness or openness of `U'` is needed. -/
theorem IsNeatLevel.mono {U U' : Subgroup (FiniteAdelicPoints R K H)} (hU : IsNeatLevel L U)
    (h : U' ≤ U) : IsNeatLevel L U' :=
  fun x γ hγ ↦ hU x γ (levelArithmetic_mono x h hγ)

variable (L) in
/-- **The trivial level is neat** when `R` is not a field, since its arithmetic groups are
trivial. -/
theorem isNeatLevel_bot (hR : ¬IsField R) :
    IsNeatLevel L (⊥ : Subgroup (FiniteAdelicPoints R K H)) := fun x γ hγ ↦ by
  rw [levelArithmetic_bot hR, Subgroup.mem_bot] at hγ
  rw [hγ, map_one]
  exact isNeatPoint_one

variable (L) in
/-- **Neatness of a level does not depend on the algebraically closed field.** A level that is
neat over one algebraically closed field `Ω` over `K` is neat over every field `L` over `K`, by
`TauCeti.HopfAlgebra.IsNeatPoint.mapValue_ofId`. -/
theorem IsNeatLevel.of_isAlgClosed {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {U : Subgroup (FiniteAdelicPoints R K H)} (hU : IsNeatLevel Ω U) : IsNeatLevel L U :=
  fun x γ hγ ↦ (hU x γ hγ).mapValue_ofId L

/-- **Conjugates of neat levels are neat.** `y U y⁻¹` is a neat level exactly when `U` is, since
`Γ_{x, yUy⁻¹} = Γ_{xy,U}`. -/
@[simp]
theorem isNeatLevel_map_conj_iff (y : FiniteAdelicPoints R K H)
    {U : Subgroup (FiniteAdelicPoints R K H)} :
    IsNeatLevel L (U.map (MulAut.conj y : FiniteAdelicPoints R K H →* FiniteAdelicPoints R K H)) ↔
      IsNeatLevel L U := by
  refine ⟨fun h x γ hγ ↦ ?_, fun h x γ hγ ↦ ?_⟩
  · rw [← inv_mul_cancel_right x y, ← levelArithmetic_map_conj] at hγ
    exact h _ γ hγ
  · rw [levelArithmetic_map_conj] at hγ
    exact h _ γ hγ

/-- **Levels of unipotent groups are neat.** If every rational point of `G` is unipotent, as for
the additive group, then every level is neat over every field: unipotent points have the single
eigenvalue `1`. -/
theorem isNeatLevel_of_forall_isUnipotentPoint
    (hG : ∀ γ : WithConv (H →ₐ[K] K), IsUnipotentPoint γ)
    (U : Subgroup (FiniteAdelicPoints R K H)) : IsNeatLevel L U :=
  fun _ γ _ ↦ ((hG γ).mapValue (Algebra.ofId K L)).isNeatPoint

end Semiring

section Torsion

universe u

variable {R : Type*} {K H : Type u} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
  {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L] [CharZero L]

/-- **Images of the arithmetic groups of a neat level are torsion free**, elementwise: over an
algebraically closed field of characteristic zero, if a homomorphism of affine groups sends an
element of some `Γ_{x,U}` to an element of finite order, then it sends it to the identity. The
target is assumed to be of finite type, but the source is not. -/
theorem IsNeatLevel.mapDomain_eq_one_of_isOfFinOrder {H' : Type u} [CommRing H']
    [HopfAlgebra K H'] {U : Subgroup (FiniteAdelicPoints R K H')} (hU : IsNeatLevel L U)
    (φ : H →ₐc[K] H') {x : FiniteAdelicPoints R K H'} {γ : WithConv (H' →ₐ[K] K)}
    (hγ : γ ∈ levelArithmetic x U) (hfin : IsOfFinOrder (BialgHom.mapDomain φ γ)) :
    BialgHom.mapDomain φ γ = 1 := by
  refine AlgHom.mapValue_injective (Algebra.ofId K L).toRingHom.injective ?_
  rw [map_one]
  refine IsNeatPoint.eq_one_of_isOfFinOrder ?_ ((AlgHom.mapValue _).isOfFinOrder hfin)
  rw [← BialgHom.mapDomain_mapValue_apply]
  exact (hU x γ hγ).mapDomain φ

/-- **The arithmetic groups of a neat level are torsion free**, elementwise: over an algebraically
closed field of characteristic zero, an element of finite order of some `Γ_{x,U}` is the
identity. -/
theorem IsNeatLevel.eq_one_of_isOfFinOrder {U : Subgroup (FiniteAdelicPoints R K H)}
    (hU : IsNeatLevel L U) {x : FiniteAdelicPoints R K H} {γ : WithConv (H →ₐ[K] K)}
    (hγ : γ ∈ levelArithmetic x U) (hfin : IsOfFinOrder γ) : γ = 1 := by
  simpa using hU.mapDomain_eq_one_of_isOfFinOrder (.id K H) hγ (by simpa using hfin)

/-- **The arithmetic groups of a neat level are torsion free**: over an algebraically closed
field of characteristic zero, every `Γ_{x,U}` of a neat level `U` is a torsion-free group. -/
theorem IsNeatLevel.isMulTorsionFree {U : Subgroup (FiniteAdelicPoints R K H)}
    (hU : IsNeatLevel L U) (x : FiniteAdelicPoints R K H) :
    IsMulTorsionFree (levelArithmetic x U) := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  intro γ hγ hfin
  exact hγ (Subtype.ext (hU.eq_one_of_isOfFinOrder γ.property
    ((levelArithmetic x U).subtype.isOfFinOrder hfin)))

end Torsion

section AdelicallyNeat

universe u

open IsDedekindDomain
open scoped TensorProduct

variable {R : Type*} {K H : Type u} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing H] [HopfAlgebra K H] {L : Type*} [Field L] [Algebra K L]
  {M : FGComoduleCat.{u, u, u} K H}
  {ι : ∀ v : HeightOneSpectrum R, L →ₐ[K] AlgebraicClosure (v.adicCompletion K)}
  {T : Set (HeightOneSpectrum R)} {U : Subgroup (FiniteAdelicPoints R K H)}

/-- **Adelically neat levels are neat.** If every element of `U` is adelically neat on a faithful
representation `M`, then `U` is a neat level over `L`: a rational point `γ` with `x⁻¹ γ x ∈ U` is
adelically neat, as adelic neatness is invariant under conjugation, and so is a neat point. -/
theorem IsAdelicallyNeatSubgroup.isNeatLevel (hM : Comodule.IsFaithful (k := K) (H := H) (V := M))
    (hU : IsAdelicallyNeatSubgroup M ι T U) : IsNeatLevel L U := fun x γ hγ ↦
  IsAdelicallyNeat.isNeatPoint_of_finiteDiagonal hM <| (isAdelicallyNeat_conj_iff x⁻¹).mp <| by
    rw [inv_inv]
    exact isAdelicallyNeatSubgroup_def.mp hU _ (mem_levelArithmetic_iff.mp hγ)

variable (L) in
/-- **One neat component forces neatness of a level.** Let `M` be a faithful representation and
`v` a finite place. If the component at `v` of every element of `U` acts on `M` by a neat
automorphism over the algebraic closure of `K_v`, then `U` is a neat level over every field `L`
over `K`. -/
theorem isNeatLevel_of_isNeat_closureLocalProjection
    (hM : Comodule.IsFaithful (k := K) (H := H) (V := M)) (v : HeightOneSpectrum R)
    (hU : ∀ g ∈ U, LinearMap.GeneralLinearGroup.IsNeat (LinearMap.GeneralLinearGroup.ofLinearEquiv
      (Comodule.pointsAction M (closureLocalProjection R K H v g)))) :
    IsNeatLevel L U :=
  -- Such a level is adelically neat at `v` over the algebraic closure of `K`.
  have h : IsNeatLevel (AlgebraicClosure K) U :=
    IsAdelicallyNeatSubgroup.isNeatLevel (ι := fun _ ↦ IsAlgClosed.lift) (T := {v}) hM
      (isAdelicallyNeatSubgroup_def.mpr fun g hg ↦ .of_isNeat (Set.mem_singleton v) (hU g hg))
  h.of_isAlgClosed L

/-- **Two pro-`p` factors of distinct residue characteristics force neatness.** Let `M` be a
faithful representation, `v, v'` finite places and `q ≠ q'` primes. Suppose that, in a basis `b`
of `K_v ⊗ M`, every element of `U` acts at `v` by the image of a matrix of a subgroup
`Γ ≤ GLₙ(𝒪_v)` whose reduction under `f`, into a ring of characteristic `q`, is a `q`-group, and
likewise at `v'` with `b'`, `Γ'`, `f'` and `q'`. Then `U` is a neat level over every field `L` with
embeddings `ι_v : L → Ω_v` over `K` into the algebraic closures of the completions, for instance
an algebraic closure of `K`. With `f` the reduction modulo the maximal ideal, this applies to a
level `U = ∏_v U_v` whose factors at `v` and `v'` act through pro-`q` and pro-`q'` subgroups of
`GLₙ(𝒪_v)` and `GL_{n'}(𝒪_{v'})`, where `q` and `q'` are the residue characteristics of `v` and
`v'` (the hypotheses force this, since `q` maps to `0` under `f`), such as pro-`v` Iwahori
subgroups. -/
theorem isNeatLevel_of_isPGroup (hM : Comodule.IsFaithful (k := K) (H := H) (V := M))
    (ι : ∀ v : HeightOneSpectrum R, L →ₐ[K] AlgebraicClosure (v.adicCompletion K))
    {v v' : HeightOneSpectrum R} {q q' : ℕ} [Fact q.Prime] [Fact q'.Prime] (hqq' : q ≠ q')
    {B B' : Type*} [CommRing B] [CommRing B'] [CharP B q] [CharP B' q']
    {f : v.adicCompletionIntegers K →+* B} {f' : v'.adicCompletionIntegers K →+* B'}
    {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (b : Module.Basis n (v.adicCompletion K) (v.adicCompletion K ⊗[K] M))
    (b' : Module.Basis n' (v'.adicCompletion K) (v'.adicCompletion K ⊗[K] M))
    {Γ : Subgroup (GL n (v.adicCompletionIntegers K))}
    {Γ' : Subgroup (GL n' (v'.adicCompletionIntegers K))}
    (hΓ : IsPGroup q (Γ.map (Matrix.GeneralLinearGroup.map f)))
    (hΓ' : IsPGroup q' (Γ'.map (Matrix.GeneralLinearGroup.map f')))
    (hU : ∀ g ∈ U, ∃ h ∈ Γ, LinearMap.toMatrix b b
      (Comodule.endOfPoint M (finiteLocalProjection R K H v g).ofConv) =
        (h : Matrix n n (v.adicCompletionIntegers K)).map
          (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)))
    (hU' : ∀ g ∈ U, ∃ h' ∈ Γ', LinearMap.toMatrix b' b'
      (Comodule.endOfPoint M (finiteLocalProjection R K H v' g).ofConv) =
        (h' : Matrix n' n' (v'.adicCompletionIntegers K)).map
          (algebraMap (v'.adicCompletionIntegers K) (v'.adicCompletion K))) :
    IsNeatLevel L U :=
  (isAdelicallyNeatSubgroup_of_isPGroup (ι := ι) (Set.mem_insert v {v'})
    (Set.mem_insert_of_mem v rfl) hqq' b b' hΓ hΓ' hU hU').isNeatLevel hM

/-- **Two pro-`v` Iwahori factors force neatness of a level of `GLₙ`.** Let `v, v'` be finite places
and `I ≤ 𝒪_v`, `I' ≤ 𝒪_{v'}` ideals whose quotients have distinct prime characteristics `q ≠ q'`.
A level `U ≤ GLₙ(𝔸_{K,f})` whose components at `v` and at `v'` are integral matrices that are
upper unitriangular modulo `I` and modulo `I'` is neat over every field `L` with embeddings
`ι_v : L → Ω_v` over `K`. With `I` and `I'` the maximal ideals, the components lie in the pro-`v`
and pro-`v'` Iwahori subgroups. -/
theorem isNeatLevel_of_mem_upperUnitriangularCongruenceSubgroup {n : ℕ}
    (ι : ∀ v : HeightOneSpectrum R, L →ₐ[K] AlgebraicClosure (v.adicCompletion K))
    {v v' : HeightOneSpectrum R} {q q' : ℕ} [Fact q.Prime] [Fact q'.Prime] (hqq' : q ≠ q')
    {I : Ideal (v.adicCompletionIntegers K)} {I' : Ideal (v'.adicCompletionIntegers K)}
    [CharP (v.adicCompletionIntegers K ⧸ I) q] [CharP (v'.adicCompletionIntegers K ⧸ I') q']
    {U : Subgroup (FiniteAdelicPoints R K (GeneralLinear.coordinateHopfAlgebra K n))}
    (hU : ∀ g ∈ U, ∃ h ∈ upperUnitriangularCongruenceSubgroup (Fin n) I,
      GeneralLinear.pointToGeneralLinear n (finiteLocalProjection R K _ v g) =
        Matrix.GeneralLinearGroup.map (algebraMap _ (v.adicCompletion K)) h)
    (hU' : ∀ g ∈ U, ∃ h' ∈ upperUnitriangularCongruenceSubgroup (Fin n) I',
      GeneralLinear.pointToGeneralLinear n (finiteLocalProjection R K _ v' g) =
        Matrix.GeneralLinearGroup.map (algebraMap _ (v'.adicCompletion K)) h') :
    IsNeatLevel L U := by
  let _ := GeneralLinear.standardComodule K n
  -- The matrix of a point in the base change of the standard basis is the matrix it names.
  have hmat (w : HeightOneSpectrum R) (g : FiniteAdelicPoints R K _)
      (h : GL (Fin n) (w.adicCompletionIntegers K))
      (hgh : GeneralLinear.pointToGeneralLinear n (finiteLocalProjection R K _ w g) =
        Matrix.GeneralLinearGroup.map (algebraMap _ (w.adicCompletion K)) h) :
      LinearMap.toMatrix ((Pi.basisFun K (Fin n)).baseChange (w.adicCompletion K))
        ((Pi.basisFun K (Fin n)).baseChange (w.adicCompletion K))
        (Comodule.endOfPoint (Fin n → K) (finiteLocalProjection R K _ w g).ofConv) =
        (h : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers K)).map
          (algebraMap _ (w.adicCompletion K)) := by
    rw [GeneralLinear.toMatrix_baseChange_basisFun_endOfPoint_standardComodule, hgh,
      Matrix.GeneralLinearGroup.val_map_apply]
  refine isNeatLevel_of_isPGroup (M := FGComoduleCat.of (Fin n → K))
    (GeneralLinear.isFaithful_standardComodule K n) ι hqq'
    ((Pi.basisFun K (Fin n)).baseChange (v.adicCompletion K))
    ((Pi.basisFun K (Fin n)).baseChange (v'.adicCompletion K))
    (isPGroup_map_upperUnitriangularCongruenceSubgroup (I := I))
    (isPGroup_map_upperUnitriangularCongruenceSubgroup (I := I'))
    (fun g hg ↦ ?_) (fun g hg ↦ ?_)
  · exact (hU g hg).imp fun h ⟨hΓh, hgh⟩ ↦ ⟨hΓh, hmat v g h hgh⟩
  · exact (hU' g hg).imp fun h' ⟨hΓh', hgh'⟩ ↦ ⟨hΓh', hmat v' g h' hgh'⟩

end AdelicallyNeat

end TauCeti.AdelicPoints
