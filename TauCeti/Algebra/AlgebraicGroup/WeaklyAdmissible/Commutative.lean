/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Basic
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Basic
import TauCeti.Algebra.Coalgebra.Cocommutative
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Submodule
import TauCeti.Algebra.Coalgebra.GroupLike.BaseChange
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Invariant

/-!
# Weakly admissible pairs for commutative groups and elliptic tori

Let `T = Spec H` be a commutative affine group over a field `E`. Let `L / E` be a field extension
with a valuation `v` with values in `ℤᵐ⁰` and an automorphism `σ` which preserves `v` and has fixed
field `E`. In the motivating case `E` is a nonarchimedean local field, `L` is the completion of its
maximal unramified extension and `σ` is the Frobenius. Let `b ∈ T(L)`, and let `l` be a cocharacter
of `T` over an extension `K / L`.

This file proves that `(b, l)` is weakly admissible if and only if `⟨χ, l⟩ = v(χ(b))` for every
character `χ` of `T` over `E`, where `v` is written additively. The group `T` need not split over
`L`. For groups which split over `L` there is also a criterion in terms of the characters over `L`
(`TauCeti.MultiplicativeType.isWeaklyAdmissiblePair_iff_cocharacterAverage_eq`).

The necessity holds for all affine groups. For the sufficiency let `V` be a representation. As `T`
is commutative, the functionals on `H` act on `V` by endomorphisms of the representation. Their
scalar extensions commute with the semilinear map `Φ = b ∘ (σ ⊗ id)` and preserve the weight
filtration of `l`. By `LinearMap.isWeaklyAdmissible_of_forall_invariant` it suffices to consider
the `Φ`-stable subspaces `W` of `L ⊗[E] V` which are stable under these endomorphisms. Such a `W` is
stable under all points of `T` over `L`, in particular under `b⁻¹`, and therefore under `σ ⊗ id`. So
`W` is the scalar extension of a subrepresentation of `V`, and its Hodge number and its Newton
number are the two sides of the equality for the determinant character of this subrepresentation.

## Elliptic tori

Let `T → G` be a homomorphism to an affine group `G` over `E` such that every character of `T` over
`E` has a nonzero power which comes from a character of `G`. An example is a maximal torus `T` of a
reductive group `G` which is elliptic, that is, anisotropic modulo the center of `G`. The image of
`(b, l)` in `G` is then weakly admissible if and only if `⟨ψ, l⟩ = v(ψ(b))` for the characters `ψ`
of `G` over `E`. This condition does not change if `l` is conjugated in `G`, and it is necessary for
every pair in `G`. So it decides whether a conjugate of `l` is weakly admissible for `b`, that is,
whether the weakly admissible locus in the flag variety of `l` has a point over `K`.

## Main results

* `TauCeti.isWeaklyAdmissiblePair_iff_forall_groupLike`: the criterion for commutative groups.
* `TauCeti.isWeaklyAdmissiblePair_of_forall_isOfFinOrder`: if all characters over `E` have finite
  order, for instance if `T` is an anisotropic torus, every pair is weakly admissible.
* `TauCeti.isWeaklyAdmissiblePair_mapDomain_iff`: the criterion for the image in `G`.
* `TauCeti.exists_isWeaklyAdmissiblePair_conjCocharacter_iff`: the criterion for the existence of a
  weakly admissible conjugate of `l` in `G`.

## References

* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Proposition 3.1.
-/

public section

open Module WithConv
open scoped TensorProduct WithZero

attribute [local instance] TauCeti.Comodule.baseChange

namespace TauCeti

variable {E L K H : Type*} [Field E] [Field L] [Algebra E L] [Field K] [Algebra E K]
  [CommRing H] [HopfAlgebra E H] {v : Valuation L ℤᵐ⁰} {σ : L ≃ₐ[E] L}
  {b : WithConv (H →ₐ[E] L)} {l : K ⊗[E] H →ₐc[K] LaurentPolynomial K}

/-- A cocharacter over `K` maps every character over `E` to a monomial. -/
private theorem exists_apply_one_tmul_eq_T {H : Type*} [CommRing H] [Bialgebra E H]
    (l : K ⊗[E] H →ₐc[K] LaurentPolynomial K) (χ : GroupLike E H) :
    ∃ n : ℤ, l (1 ⊗ₜ χ.val) = LaurentPolynomial.T n := by
  obtain ⟨n, hn⟩ := LaurentPolynomial.isGroupLikeElem_iff_mem_range_T.1
    (((isGroupLikeElem_one_tmul_iff χ.val).2 χ.isGroupLikeElem_val).map l)
  exact ⟨n, hn.symm⟩

/-- If the equality `⟨χ, l⟩ = v(χ(b))` holds for a nonzero power of a character, it holds for the
character. -/
private theorem apply_one_tmul_eq_T_of_pow {χ : GroupLike E H} {n : ℕ} (hn : n ≠ 0)
    (h : l (1 ⊗ₜ (χ ^ n).val) = .T (-WithZero.log (v (b.ofConv (χ ^ n).val)))) :
    l (1 ⊗ₜ χ.val) = .T (-WithZero.log (v (b.ofConv χ.val))) := by
  obtain ⟨m, hm⟩ := exists_apply_one_tmul_eq_T l χ
  have hpow : (1 : K) ⊗ₜ[E] (χ ^ n).val = (1 ⊗ₜ χ.val) ^ n := by simp
  rw [hpow, map_pow, hm, LaurentPolynomial.T_pow, GroupLike.val_pow, map_pow, map_pow,
    WithZero.log_pow, nsmul_eq_mul, ← mul_neg] at h
  have := AddMonoidAlgebra.single_left_injective one_ne_zero h
  rw [hm, mul_left_cancel₀ (Nat.cast_ne_zero.2 hn) this]

/-- Let `σ` have fixed field `E`, and let `W` be a subspace of `L ⊗[E] V` which is stable under
`b ∘ (σ ⊗ id)` and under the functionals on `H`. Then `W` is the scalar extension of a
subrepresentation of `V`. -/
private theorem exists_subcomodule_baseChange_eq
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap E L)) {V : Type*} [AddCommGroup V] [Module E V]
    [Comodule E H V] {W : Submodule L (L ⊗[E] V)}
    (hW : ∀ x ∈ W, Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b x ∈ W)
    (hWf : ∀ q : WithConv (H →ₗ[E] E), ∀ x ∈ W,
      (Comodule.convolutionAction (M := V) q).baseChange L x ∈ W) :
    ∃ N : Subcomodule E H V, N.carrier.baseChange L = W := by
  have hWσ (x) (hx : x ∈ W) : σ • x ∈ W := by
    have := Comodule.endOfPoint_mem_of_forall_convolutionAction_mem L W hWf b⁻¹.ofConv (hW x hx)
    rwa [← Comodule.semilinearEndOfPoint_convMul, inv_mul_cancel,
      Comodule.semilinearEndOfPoint_convOne, ScalarAut.rTensor_toLinearMap_eq_smul] at this
  refine ⟨.ofSubmodule _ fun m hm ↦ Submodule.coact_mem_range_of_forall_coactComponent_mem _
    (fun q m hm ↦ ?_) hm, W.baseChange_comap_eq_of_forall_algEquiv_smul_mem hσ hWσ⟩
  simpa [Comodule.coactComponent_apply] using hWf (toConv q) _ hm

variable [Algebra L K] [IsScalarTower E L K]

/-- If `⟨χ, l⟩ = v(χ(b))` for the characters over `E`, the Hodge number of every representation is
its Newton number, because both are read off from the determinant character. -/
private theorem hodgeNumber_eq_newtonNumber_of_forall_groupLike (hv : ∀ x, v (σ x) = v x)
    (h : ∀ χ : GroupLike E H, l (1 ⊗ₜ χ.val) = .T (-WithZero.log (v (b.ofConv χ.val))))
    (V : Type*) [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Comodule E H V] :
    hodgeNumber (l.towerWeightFiltration L V) =
      (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).newtonNumber v := by
  rw [Comodule.newtonNumber_semilinearEndOfPoint hv (finBasis E V)]
  exact l.hodgeNumber_towerWeightFiltration (finBasis E V)
    (h ⟨_, Comodule.isGroupLikeElem_det_coefficientMatrix (finBasis E V)⟩)

/-- The necessity of the criterion, for all affine groups. -/
private theorem IsWeaklyAdmissiblePair.apply_one_tmul_eq_T {H : Type*} [CommRing H]
    [Bialgebra E H] {b : WithConv (H →ₐ[E] L)} {l : K ⊗[E] H →ₐc[K] LaurentPolynomial K}
    (h : IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b l) (hv : ∀ x, v (σ x) = v x)
    (χ : GroupLike E H) : l (1 ⊗ₜ χ.val) = .T (-WithZero.log (v (b.ofConv χ.val))) := by
  obtain ⟨n, hn⟩ := exists_apply_one_tmul_eq_T l χ
  rw [hn, ← h.eq_neg_log_of_groupLike hv χ hn]

variable [Coalgebra.IsCocomm E H] (hv : ∀ x, v (σ x) = v x)
  (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap E L))
include hv hσ

/-- The sufficiency of the criterion, for a single representation. -/
private theorem isWeaklyAdmissible_of_forall_groupLike
    (h : ∀ χ : GroupLike E H, l (1 ⊗ₜ χ.val) = .T (-WithZero.log (v (b.ofConv χ.val))))
    (V : Type*) [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Comodule E H V] :
    (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).IsWeaklyAdmissible v
      (l.towerWeightFiltration L V) := by
  -- the functionals on `H` act by endomorphisms of the representation
  let f (q : WithConv (H →ₗ[E] E)) : Comodule.Hom E H V V :=
    q.ofConv.coactComponentEndOfCentral q.ofConv.lid_rTensor_comp_comul_of_isCocomm
  have hf (q) : (f q).toLinearMap = Comodule.convolutionAction q := LinearMap.ext fun x ↦ by
    rw [LinearMap.coactComponentEndOfCentral_toLinearMap, Comodule.convolutionAction_apply,
      Comodule.coactComponent_apply]
  have : RingHomSurjective ((σ : L →ₐ[E] L) : L →+* L) := ⟨σ.surjective⟩
  refine LinearMap.isWeaklyAdmissible_of_forall_invariant hv
    (Comodule.semilinearEndOfPoint_injective σ.injective b) (l.towerWeightFiltration_antitone L V)
    (l.eventually_towerWeightFiltration_eq_top L V).exists
    (l.eventually_towerWeightFiltration_eq_bot L V).exists
    (Set.range fun q ↦ (f q).toLinearMap.baseChange L) ?_ ?_
    (hodgeNumber_eq_newtonNumber_of_forall_groupLike hv h V) ?_
  · rintro _ ⟨q, rfl⟩ x
    exact Comodule.baseChange_semilinearEndOfPoint _ (f q) b x
  · rintro _ ⟨q, rfl⟩ i
    exact l.towerWeightFiltration_le_comap (f q) i
  intro W hW hWS
  obtain ⟨N, rfl⟩ := exists_subcomodule_baseChange_eq hσ hW fun q x hx ↦ by
    rw [← hf]; exact hWS _ ⟨q, rfl⟩ hx
  -- the two numbers of `L ⊗ N` are those of the representation `N`
  have hinj : Function.Injective N.subtype := fun x y h ↦ Subtype.ext (by simpa using h)
  have hsub : N.subtype.toLinearMap = N.carrier.subtype := LinearMap.ext N.subtype_apply
  let g : L ⊗[E] N ≃ₗ[L] N.carrier.baseChange L := LinearEquiv.ofInjective
    (N.carrier.subtype.baseChange L)
    (Module.Flat.lTensor_preserves_injective_linearMap _ N.carrier.injective_subtype)
  have hg : N.subtype.toLinearMap.baseChange L =
      (N.carrier.baseChange L).subtype ∘ₗ g.toLinearMap := by rw [hsub]; rfl
  have hnewton := LinearMap.newtonNumber_congr (σ := ((σ : L →ₐ[E] L) : L →+* L)) hv
    (N' := ↥(N.carrier.baseChange L)) g
    (Φ := Comodule.semilinearEndOfPoint N (σ : L →ₐ[E] L) b)
    (Ψ := (Comodule.semilinearEndOfPoint V (σ : L →ₐ[E] L) b).restrict hW) fun x ↦ Subtype.ext <| by
      have := Comodule.baseChange_semilinearEndOfPoint (σ : L →ₐ[E] L) N.subtype b x
      rwa [hg] at this
  rw [← hnewton, ← hodgeNumber_eq_newtonNumber_of_forall_groupLike hv h N,
    funext (l.towerWeightFiltration_eq_comap_of_injective N.subtype hinj), hg,
    LinearMap.baseChange_comp]
  exact (hodgeNumber_comap_linearEquiv (g.baseChange L K _ _) _).ge

/-- **Weak admissibility for commutative groups.** Let `σ` preserve the valuation `v` and have fixed
field `E`. For a commutative affine group `T` over `E`, a point `b ∈ T(L)` and a cocharacter `l` of
`T` over `K` form a weakly admissible pair if and only if, for every character `χ` of `T` over `E`,
the pairing of `l` with `χ` is the additive valuation of `χ(b)`. -/
theorem isWeaklyAdmissiblePair_iff_forall_groupLike :
    IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b l ↔
      ∀ χ : GroupLike E H, l (1 ⊗ₜ χ.val) = .T (-WithZero.log (v (b.ofConv χ.val))) :=
  ⟨fun h ↦ h.apply_one_tmul_eq_T hv, fun h ↦ isWeaklyAdmissiblePair_iff.2 fun _ _ ↦
    isWeaklyAdmissible_of_forall_groupLike hv hσ h _⟩

/-- If all characters over `E` of a commutative affine group have finite order, for instance if the
group is an anisotropic torus, then every pair is weakly admissible. -/
theorem isWeaklyAdmissiblePair_of_forall_isOfFinOrder (h : ∀ χ : GroupLike E H, IsOfFinOrder χ) :
    IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) b l :=
  (isWeaklyAdmissiblePair_iff_forall_groupLike hv hσ).2 fun χ ↦ by
    obtain ⟨n, hn, hχ⟩ := isOfFinOrder_iff_pow_eq_one.1 (h χ)
    exact apply_one_tmul_eq_T_of_pow hn.ne' (by simp [hχ, ← Algebra.TensorProduct.one_def])

/-- **Weak admissibility for elliptic tori.** Let `T → G` be a homomorphism from a commutative
affine group, given by the morphism `φ` of coordinate rings, such that every character of `T` over
`E` has a nonzero power which comes from a character of `G`. This holds for the elliptic maximal
tori of reductive groups. The image in `G` of a pair `(b, l)` of `T` is weakly admissible if and
only if, for every character `ψ` of `G` over `E`, the pairing of `l` with `ψ` is the additive
valuation of `ψ(b)`. -/
theorem isWeaklyAdmissiblePair_mapDomain_iff {H' : Type*} [CommRing H'] [Bialgebra E H']
    (φ : H' →ₐc[E] H)
    (hφ : ∀ χ : GroupLike E H, ∃ n ≠ 0, ∃ ψ : GroupLike E H', φ ψ.val = (χ ^ n).val) :
    IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) (BialgHom.mapDomain φ b)
        (l.comp (Bialgebra.TensorProduct.map (.id K K) φ)) ↔
      ∀ ψ : GroupLike E H', l (1 ⊗ₜ φ ψ.val) = .T (-WithZero.log (v (b.ofConv (φ ψ.val)))) := by
  refine ⟨fun h ψ ↦ by simpa using h.apply_one_tmul_eq_T hv ψ, fun h ↦
    ((isWeaklyAdmissiblePair_iff_forall_groupLike hv hσ).2 fun χ ↦ ?_).mapDomain φ⟩
  obtain ⟨n, hn, ψ, hψ⟩ := hφ χ
  exact apply_one_tmul_eq_T_of_pow hn (hψ ▸ h ψ)

/-- **Nonemptiness of the weakly admissible locus for elliptic tori.** Let `T → G` be as in
`TauCeti.isWeaklyAdmissiblePair_mapDomain_iff`, let `b ∈ T(L)` and let `l` be a cocharacter of `T`.
Some conjugate of `l` by a point of `G` over `K` forms a weakly admissible pair with the image of
`b` in `G` if and only if, for every character `ψ` of `G` over `E`, the pairing of `l` with `ψ` is
the additive valuation of `ψ(b)`. -/
theorem exists_isWeaklyAdmissiblePair_conjCocharacter_iff {H' : Type*} [CommRing H']
    [HopfAlgebra E H'] (φ : H' →ₐc[E] H)
    (hφ : ∀ χ : GroupLike E H, ∃ n ≠ 0, ∃ ψ : GroupLike E H', φ ψ.val = (χ ^ n).val) :
    (∃ g : WithConv (K ⊗[E] H' →ₐ[K] K),
      IsWeaklyAdmissiblePair v (σ : L →ₐ[E] L) (BialgHom.mapDomain φ b)
        ((l.comp (Bialgebra.TensorProduct.map (.id K K) φ)).conjCocharacter g)) ↔
      ∀ ψ : GroupLike E H', l (1 ⊗ₜ φ ψ.val) = .T (-WithZero.log (v (b.ofConv (φ ψ.val)))) := by
  refine ⟨fun ⟨g, h⟩ ψ ↦ ?_, fun h ↦ ⟨1, ?_⟩⟩
  · -- the pairing with a character does not change under conjugation
    have hψ := HopfAlgebra.pointConjugationAlgHom_apply_of_mem_classFunctions
      (HopfAlgebra.mem_classFunctions_of_isGroupLikeElem
        ((isGroupLikeElem_one_tmul_iff (K := K) ψ.val).2 ψ.isGroupLikeElem_val)) g
    simpa [hψ] using h.apply_one_tmul_eq_T hv ψ
  · rw [BialgHom.conjCocharacter_one]
    exact (isWeaklyAdmissiblePair_mapDomain_iff hv hσ φ hφ).2 h

end TauCeti
