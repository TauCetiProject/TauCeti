/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Tower
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Basic
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Tower
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.DegreeSum

/-!
# Weakly admissible pairs of a point and a cocharacter

Let `G = Spec H` be an affine group over a field `E`, let `L / E` be a field extension with an
endomorphism `σ` over `E` and a valuation `v` with values in `ℤᵐ⁰`, and let `K / L` be a field
extension. In the motivating case `E` is a nonarchimedean local field, `L` is the completion of its
maximal unramified extension and `σ` is the Frobenius. A point `b ∈ G(L)` and a cocharacter `l` of
`G` over `K` give for every finite-dimensional representation `V` of `G`

* the `σ`-semilinear endomorphism `b ∘ (σ ⊗ id)` of `N = L ⊗[E] V`, and
* the filtration of `K ⊗[L] N = K ⊗[E] V` by the weights of `l`: step `i` is the sum of the weight
  spaces of weights at least `i` (`BialgHom.towerWeightFiltration`).

The pair `(b, l)` is **weakly admissible** if for every representation on `V = E ^ n` this filtered
isocrystal is weakly admissible: its Hodge number is its Newton number, and the Hodge number of each
stable subspace is at most its Newton number. If `σ` preserves `v`, as the Frobenius does, the same
holds for every finite-dimensional `V`. This is the condition of Rapoport and Zink that defines the
weakly admissible locus in the flag variety of `l`.

This file proves the formal properties of the condition. It does not change if `l` is conjugated by
a point of its parabolic subgroup `P(l)`. So it depends only on the point that `l` defines in its
flag variety. It is preserved by homomorphisms of groups.

The other properties are proved under the assumption that `σ` preserves `v`. The condition does not
change if `b` is replaced by `g b σ(g)⁻¹` and `l` by its conjugate by `g`, for `g ∈ G(L)`. If
`(b, l)` is weakly admissible, then `⟨χ, l⟩ = v(χ(b))` for each character `χ` of `G` over `E`, where
`v` is written additively. This is the equality of the images of `b` and `l` that remains visible on
characters over `E`, and so it is only a rational form of the equality of Kottwitz invariants. The
Newton number of a representation is the valuation of its determinant character at `b`. So if these
equalities hold for all characters over `E`, the Hodge number of every representation is its Newton
number.

## Main definitions

* `TauCeti.IsWeaklyAdmissiblePair`: weakly admissible pairs.

## Main results

* `TauCeti.Comodule.newtonNumber_semilinearEndOfPoint`: the Newton number of the isocrystal of `b`
  and a representation is the valuation of its determinant character at `b`.
* `TauCeti.IsWeaklyAdmissiblePair.isWeaklyAdmissible`: the condition for every finite-dimensional
  representation, if `σ` preserves `v`. The definition uses only the representations on `E ^ n`.
* `TauCeti.IsWeaklyAdmissiblePair.conj`, `TauCeti.isWeaklyAdmissiblePair_conj_iff`,
  `TauCeti.isWeaklyAdmissiblePair_conjCocharacter_iff_of_mem_parabolic`: invariance under
  conjugation.
* `TauCeti.IsWeaklyAdmissiblePair.mapDomain`: functoriality in the group.
* `TauCeti.IsWeaklyAdmissiblePair.eq_neg_log_of_groupLike`,
  `TauCeti.IsWeaklyAdmissiblePair.apply_one_tmul_eq_T`: the necessary condition on characters, for
  a given pairing `n` of `l` with `χ`, and as a formula for the value of `l` at `χ`.
* `TauCeti.IsWeaklyAdmissiblePair.le_neg_log_of_eq_smul`: the necessary condition on eigenvectors:
  if `b ∘ (σ ⊗ id)` multiplies a nonzero `x` by `c` and `1 ⊗ x` lies in step `i`, then `i ≤ v(c)`.
* `TauCeti.IsWeaklyAdmissiblePair.le_neg_log_of_towerWeightFiltration_eq_top`: the same bound for
  any conjugate of `l`, if step `i` of the filtration defined by `l` is everything.
* `TauCeti.apply_one_tmul_eq_T_of_pow`: the condition for a character follows from the one for a
  nonzero power.
* `TauCeti.hodgeNumber_towerWeightFiltration_eq_newtonNumber`: under this condition the Hodge number
  of every representation is its Newton number.

## References

* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Section 3.
-/

public section

open Module TauCeti WithConv
open scoped TensorProduct WithZero

attribute [local instance] Comodule.baseChange

namespace TauCeti

/-- **The Newton number is the valuation of the determinant.** Let `σ` preserve the valuation `v`
and let `V` be a comodule with a finite basis `e`. The Newton number of the `σ`-semilinear map
`b ∘ (σ ⊗ id)` of `L ⊗[E] V` is the additive valuation of the value at `b` of the determinant of the
coefficient matrix of `V`. -/
theorem Comodule.newtonNumber_semilinearEndOfPoint {E L H V ι : Type*} [CommRing E] [Field L]
    [Algebra E L] [CommRing H] [Bialgebra E H] {v : Valuation L ℤᵐ⁰} {σ : L →ₐ[E] L}
    (hv : ∀ x, v (σ x) = v x) [AddCommGroup V] [Module E V] [Module.Finite E V] [Comodule E H V]
    [Fintype ι] [DecidableEq ι] (e : Basis ι E V) (b : WithConv (H →ₐ[E] L)) :
    (semilinearEndOfPoint V σ b).newtonNumber v =
      -WithZero.log (v (b.ofConv (coefficientMatrix (C := H) e).det)) := by
  rw [LinearMap.newtonNumber_eq_neg_log (σ := (σ : L →+* L)) hv _ (e.baseChange L), AlgHom.map_det,
    AlgHom.mapMatrix_apply, ← toMatrix_endOfPoint]
  congr! 4
  ext i j
  simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply]

variable {E L K H : Type*} [Field E] [Field L] [Algebra E L] [Field K]
  [Algebra E K] [Algebra L K] [IsScalarTower E L K]

section Bialgebra

variable [Semiring H] [Bialgebra E H] (v : Valuation L ℤᵐ⁰) (σ : L →ₐ[E] L)
  (b : WithConv (H →ₐ[E] L)) (l : K ⊗[E] H →ₐc[K] LaurentPolynomial K)

/-- **Weakly admissible pairs.** Let `G = Spec H` be an affine group over `E`. A point `b` of `G`
with values in `L` and a cocharacter `l` of `G` over `K` form a weakly admissible pair if, for every
representation of `G` on `V = E ^ n`, the filtration of `K ⊗[L] (L ⊗[E] V)` by the weights of `l` is
weakly admissible for the `σ`-semilinear map `b ∘ (σ ⊗ id)`. If `σ` preserves `v`, the same then
holds for every finite-dimensional representation; see
`TauCeti.IsWeaklyAdmissiblePair.isWeaklyAdmissible`. -/
def IsWeaklyAdmissiblePair : Prop :=
  ∀ (n : ℕ) (_ : Comodule E H (Fin n → E)),
    (Comodule.semilinearEndOfPoint (Fin n → E) σ b).IsWeaklyAdmissible v
      (l.towerWeightFiltration L (Fin n → E))

variable {v σ b l}

/-- The defining property of a weakly admissible pair. -/
theorem isWeaklyAdmissiblePair_iff : IsWeaklyAdmissiblePair v σ b l ↔
    ∀ (n : ℕ) (_ : Comodule E H (Fin n → E)),
      (Comodule.semilinearEndOfPoint (Fin n → E) σ b).IsWeaklyAdmissible v
        (l.towerWeightFiltration L (Fin n → E)) :=
  Iff.rfl

namespace IsWeaklyAdmissiblePair

/-- A weakly admissible pair gives a weakly admissible filtration on every finite-dimensional
representation, provided that `σ` preserves the valuation. -/
theorem isWeaklyAdmissible (hv : ∀ x, v (σ x) = v x) (h : IsWeaklyAdmissiblePair v σ b l)
    (V : Type*) [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Comodule E H V] :
    (Comodule.semilinearEndOfPoint V σ b).IsWeaklyAdmissible v (l.towerWeightFiltration L V) := by
  let e := (finBasis E V).equivFun
  let _ : Comodule E H (Fin (finrank E V) → E) := Comodule.Transport e
  let f := Comodule.transportToHom (C := H) e
  have hf : f.toLinearMap = e.toLinearMap := Comodule.transportToHom_toLinearMap e
  have hFil : l.towerWeightFiltration L V = fun i ↦ (l.towerWeightFiltration L _ i).comap
      ((e.baseChange E L _ _).baseChange L K _ _).toLinearMap := funext fun i ↦ by
    rw [l.towerWeightFiltration_eq_comap_of_injective f (by
      rw [← Comodule.Hom.coe_toLinearMap, hf]; exact e.injective), hf,
      LinearEquiv.coe_baseChange, LinearEquiv.coe_baseChange]
  rw [hFil]
  refine (h _ _).comap_linearEquiv (σ := (σ : L →+* L)) hv (e.baseChange E L _ _) fun x ↦ ?_
  have := Comodule.baseChange_semilinearEndOfPoint σ f b x
  rwa [hf] at this

/-- **Functoriality.** The image of a weakly admissible pair under a homomorphism of groups is
weakly admissible. The homomorphism is given by the morphism `φ` of coordinate rings. -/
theorem mapDomain {H' : Type*} [Semiring H'] [Bialgebra E H'] {b : WithConv (H' →ₐ[E] L)}
    {l : K ⊗[E] H' →ₐc[K] LaurentPolynomial K} (h : IsWeaklyAdmissiblePair v σ b l)
    (φ : H →ₐc[E] H') :
    IsWeaklyAdmissiblePair v σ (BialgHom.mapDomain φ b)
      (l.comp (Bialgebra.TensorProduct.map (.id K K) φ)) := fun n _ ↦ by
  rw [← Comodule.semilinearEndOfPoint_corestrict,
    ← funext (l.towerWeightFiltration_corestrict φ)]
  exact h n (Comodule.Corestrict φ.toCoalgHom)

/-- **The rational Kottwitz equality on characters.** Let `σ` preserve the valuation `v`, let
`(b, l)` be weakly admissible and let `χ` be a character over `E`. If `n` is the pairing of `l` with
`χ`, so that `l (1 ⊗ χ) = T n`, then `n` is the additive valuation of `χ(b)`. -/
theorem eq_neg_log_of_groupLike (hv : ∀ x, v (σ x) = v x) (h : IsWeaklyAdmissiblePair v σ b l)
    (χ : GroupLike E H) {n : ℤ} (hn : l (1 ⊗ₜ χ.val) = LaurentPolynomial.T n) :
    n = -WithZero.log (v (b.ofConv χ.val)) := by
  let _ : Comodule E H E := Comodule.groupLike χ
  let e : Basis Unit L (L ⊗[E] E) := (Basis.singleton Unit E).baseChange L
  have hFil := l.hasFiltrationType_towerWeightFiltration_groupLike (L := L) χ hn
  have hWA := (h.isWeaklyAdmissible hv E).hodgeNumber_eq
  rw [hFil.hodgeNumber_eq, LinearMap.newtonNumber_eq_neg_log (σ := (σ : L →+* L)) hv _ e] at hWA
  have hdet : e.toMatrix (Comodule.semilinearEndOfPoint E σ b ∘ e) () () = b.ofConv χ.val := by
    simp [Basis.toMatrix_apply, e, Comodule.endOfPoint_groupLike]
  simpa [Matrix.det_unique, hdet] using hWA

/-- **The rational Kottwitz equality as a formula for `l (1 ⊗ χ)`.** Let `σ` preserve the valuation
`v` and let `(b, l)` be weakly admissible. Then `l` maps every character `χ` over `E` to `T n`,
where `n` is the additive valuation of `χ(b)`. -/
theorem apply_one_tmul_eq_T (hv : ∀ x, v (σ x) = v x) (h : IsWeaklyAdmissiblePair v σ b l)
    (χ : GroupLike E H) :
    l (1 ⊗ₜ χ.val) = LaurentPolynomial.T (-WithZero.log (v (b.ofConv χ.val))) := by
  obtain ⟨n, hn⟩ := l.exists_apply_groupLike_eq_T (groupLikeBaseChange χ)
  rw [val_groupLikeBaseChange] at hn
  rw [hn, ← h.eq_neg_log_of_groupLike hv χ hn]

end IsWeaklyAdmissiblePair

omit [Algebra L K] [IsScalarTower E L K] in
/-- If the equality `⟨χ, l⟩ = v(χ(b))` holds for a nonzero power of a character, it holds for the
character. -/
theorem apply_one_tmul_eq_T_of_pow {χ : GroupLike E H} {n : ℕ} (hn : n ≠ 0)
    (h : l (1 ⊗ₜ (χ ^ n).val) = .T (-WithZero.log (v (b.ofConv (χ ^ n).val)))) :
    l (1 ⊗ₜ χ.val) = .T (-WithZero.log (v (b.ofConv χ.val))) := by
  obtain ⟨m, hm⟩ := l.exists_apply_groupLike_eq_T (groupLikeBaseChange χ)
  rw [val_groupLikeBaseChange] at hm
  have hpow : (1 : K) ⊗ₜ[E] (χ ^ n).val = (1 ⊗ₜ χ.val) ^ n := by simp
  rw [hpow, map_pow, hm, LaurentPolynomial.T_pow, GroupLike.val_pow, map_pow, map_pow,
    WithZero.log_pow, nsmul_eq_mul, ← mul_neg] at h
  have := AddMonoidAlgebra.single_left_injective one_ne_zero h
  rw [hm, mul_left_cancel₀ (Nat.cast_ne_zero.2 hn) this]

end Bialgebra

/-- **The Hodge number is the Newton number under the rational Kottwitz equality.** Let `σ` preserve
the valuation `v`. If `⟨χ, l⟩ = v(χ(b))` for the characters `χ` over `E`, the Hodge number of every
representation is its Newton number, because both are read off from the determinant character. -/
theorem hodgeNumber_towerWeightFiltration_eq_newtonNumber [CommRing H] [Bialgebra E H]
    {v : Valuation L ℤᵐ⁰} {σ : L →ₐ[E] L} (hv : ∀ x, v (σ x) = v x) {b : WithConv (H →ₐ[E] L)}
    {l : K ⊗[E] H →ₐc[K] LaurentPolynomial K}
    (h : ∀ χ : GroupLike E H, l (1 ⊗ₜ χ.val) = .T (-WithZero.log (v (b.ofConv χ.val))))
    (V : Type*) [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Comodule E H V] :
    hodgeNumber (l.towerWeightFiltration L V) =
      (Comodule.semilinearEndOfPoint V σ b).newtonNumber v := by
  rw [Comodule.newtonNumber_semilinearEndOfPoint hv (finBasis E V)]
  exact l.hodgeNumber_towerWeightFiltration (finBasis E V)
    (h ⟨_, Comodule.isGroupLikeElem_det_coefficientMatrix (finBasis E V)⟩)

section Eigenvector

variable [Semiring H] [HopfAlgebra E H] {v : Valuation L ℤᵐ⁰} {σ : L →ₐ[E] L}
  {b : WithConv (H →ₐ[E] L)} {l : K ⊗[E] H →ₐc[K] LaurentPolynomial K}

/-- **Weak admissibility on an eigenvector.** Let `σ` preserve the valuation `v`, let `(b, l)` be
weakly admissible and let `V` be a finite-dimensional representation. If `b ∘ (σ ⊗ id)` multiplies a
nonzero vector `x` of `L ⊗[E] V` by `c`, and if `1 ⊗ x` lies in step `i` of the filtration defined
by `l`, then `i` is at most the additive valuation of `c`. -/
theorem IsWeaklyAdmissiblePair.le_neg_log_of_eq_smul (hv : ∀ x, v (σ x) = v x)
    (h : IsWeaklyAdmissiblePair v σ b l) {V : Type*} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] [Comodule E H V]
    {x : L ⊗[E] V} (hx : x ≠ 0) {c : L} (hc : Comodule.semilinearEndOfPoint V σ b x = c • x)
    {i : ℤ} (hi : 1 ⊗ₜ x ∈ l.towerWeightFiltration L V i) : i ≤ -WithZero.log (v c) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hx (Comodule.semilinearEndOfPoint_injective σ.injective b
      (by rw [hc, LinearMap.map_zero]))
  obtain ⟨d, hd⟩ := (l.eventually_towerWeightFiltration_eq_bot L V).exists
  simpa using (h.isWeaklyAdmissible hv V).sum_range_le_of_iterate_eq_smul (s := 1) hv
    (l.towerWeightFiltration_antitone L V) (bot_unique (iInf_le_of_le d hd.le)) hx hc0
    (by rwa [Function.iterate_one])
    (w := fun _ ↦ i) fun j hj ↦ by rwa [Nat.lt_one_iff.1 hj, Function.iterate_zero_apply]

end Eigenvector

section HopfAlgebra

variable [CommSemiring H] [HopfAlgebra E H] {v : Valuation L ℤᵐ⁰} {σ : L →ₐ[E] L}
  {b : WithConv (H →ₐ[E] L)} {l : K ⊗[E] H →ₐc[K] LaurentPolynomial K}

namespace IsWeaklyAdmissiblePair

/-- **Weak admissibility of a conjugate on an eigenvector.** Let `σ` preserve the valuation `v`, let
`l` be a cocharacter of `G` over an extension `F` of `L`, and suppose that `b` and the conjugate of
`l` by some point `g` of `G` over `K` form a weakly admissible pair. If step `i` of the filtration
defined by `l` on a finite-dimensional representation `V` is everything, then `i` is at most the
additive valuation of every eigenvalue of `b ∘ (σ ⊗ id)` on `L ⊗[E] V`. -/
theorem le_neg_log_of_towerWeightFiltration_eq_top {F : Type*} [CommSemiring F] [Algebra E F]
    [Algebra L F] [IsScalarTower E L F] [Algebra F K] [IsScalarTower E F K]
    {l : F ⊗[E] H →ₐc[F] LaurentPolynomial F} {g : WithConv (H →ₐ[E] K)}
    (h : IsWeaklyAdmissiblePair v σ b (((l.baseChangeCocharacter K).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv E F H K).symm.toBialgHom).conjCocharacter
        (AlgHom.baseChangePointsMulEquiv g)))
    (hv : ∀ x, v (σ x) = v x) {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Comodule E H V] {i : ℤ} (hi : l.towerWeightFiltration L V i = ⊤) {x : L ⊗[E] V} (hx : x ≠ 0)
    {c : L} (hc : Comodule.semilinearEndOfPoint V σ b x = c • x) : i ≤ -WithZero.log (v c) :=
  h.le_neg_log_of_eq_smul hv hx hc
    (BialgHom.towerWeightFiltration_conjCocharacter_eq_top g hi ▸ Submodule.mem_top)

/-- **Invariance under twisted conjugation.** Let `σ` preserve the valuation `v`. If `(b, l)` is
weakly admissible and `g ∈ G(L)`, then the pair of `g b σ(g)⁻¹` and of the conjugate of `l` by `g`
is weakly admissible. -/
theorem conj (hv : ∀ x, v (σ x) = v x) (h : IsWeaklyAdmissiblePair v σ b l)
    (g : WithConv (H →ₐ[E] L)) :
    IsWeaklyAdmissiblePair v σ (g * b * (AlgHom.mapValue σ g)⁻¹)
      (l.conjCocharacter (AlgHom.baseChangePointsMulEquiv (K := K)
        (AlgHom.mapValue (IsScalarTower.toAlgHom E L K) g))) := fun n _ ↦ by
  rw [funext (l.towerWeightFiltration_conjCocharacter g)]
  refine (h n _).comap_linearEquiv (σ := (σ : L →+* L)) hv (Comodule.pointsAction _ g).symm
    fun x ↦ ?_
  have hg (y) : Comodule.pointsAction (Fin n → E) g y =
      Comodule.endOfPoint (Fin n → E) g.ofConv y := by
    rw [← Comodule.pointsAction_toLinearMap, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_eq, hg, Comodule.endOfPoint_semilinearEndOfPoint, ← hg,
    LinearEquiv.apply_symm_apply]

end IsWeaklyAdmissiblePair

/-- If `σ` preserves the valuation `v`, twisted conjugation of `b` and conjugation of `l` by the
same `g ∈ G(L)` do not affect weak admissibility. -/
theorem isWeaklyAdmissiblePair_conj_iff (hv : ∀ x, v (σ x) = v x) (g : WithConv (H →ₐ[E] L)) :
    IsWeaklyAdmissiblePair v σ (g * b * (AlgHom.mapValue σ g)⁻¹)
        (l.conjCocharacter (AlgHom.baseChangePointsMulEquiv (K := K)
          (AlgHom.mapValue (IsScalarTower.toAlgHom E L K) g))) ↔
      IsWeaklyAdmissiblePair v σ b l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj hv g⟩
  simpa only [BialgHom.conjCocharacter_conjCocharacter, ← map_mul, map_inv, inv_inv, mul_assoc,
    inv_mul_cancel, inv_mul_cancel_left, mul_one, map_one, BialgHom.conjCocharacter_one]
    using h.conj hv g⁻¹

/-- Weak admissibility of `(b, l)` depends only on the filtration defined by `l`: it does not change
if `l` is conjugated by a point of its parabolic subgroup `P(l)`. -/
@[simp]
theorem isWeaklyAdmissiblePair_conjCocharacter_iff_of_mem_parabolic
    {p : WithConv (K ⊗[E] H →ₐ[K] K)} (hp : p ∈ Cocharacter.parabolic K l) :
    IsWeaklyAdmissiblePair v σ b (l.conjCocharacter p) ↔ IsWeaklyAdmissiblePair v σ b l := by
  simp only [isWeaklyAdmissiblePair_iff,
    funext (l.towerWeightFiltration_conjCocharacter_of_mem_parabolic hp)]

end HopfAlgebra

end TauCeti
