/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Basic
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Bounds
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Exact
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Comparison
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Weakly admissible pairs of a point and a cocharacter

Let `G = Spec H` be an affine group over a field `E`, let `L / E` be a field extension with an
endomorphism `σ` over `E` and a valuation `v` with values in `ℤᵐ⁰`, and let `K / L` be a field
extension. In the motivating case `E` is a nonarchimedean local field, `L` is the completion of its
maximal unramified extension and `σ` is the Frobenius. A point `b ∈ G(L)` and a cocharacter `l` of
`G` over `K` give for every finite-dimensional representation `V` of `G`

* the `σ`-semilinear endomorphism `b ∘ (σ ⊗ id)` of `N = L ⊗[E] V`, and
* the filtration of `K ⊗[L] N = K ⊗[E] V` by the weights of `l`: step `i` is the sum of the weight
  spaces of weights at least `i`.

The pair `(b, l)` is **weakly admissible** if for every representation on `V = E ^ n` this filtered
isocrystal is weakly admissible: its Hodge number is its Newton number, and the Hodge number of each
stable subspace is at most its Newton number. If `σ` preserves `v`, as the Frobenius does, the same
holds for every finite-dimensional `V`. This is the condition of Rapoport and Zink that defines the
weakly admissible locus in the flag variety of `l`.

This file proves the formal properties of the condition. It does not change if `l` is conjugated by
a point of its parabolic subgroup `P(l)`. So it depends only on the point that `l` defines in its
flag variety. It is preserved by homomorphisms of groups. Two further properties are proved under
the assumption that `σ` preserves `v`. The condition does not change if `b` is replaced by
`g b σ(g)⁻¹` and `l` by its conjugate by `g`, for `g ∈ G(L)`. If `(b, l)` is weakly admissible, then
`⟨χ, l⟩ = v(χ(b))` for each character `χ` of `G` over `E`, where `v` is written additively. This is
the equality of the images of `b` and `l` that remains visible on characters over `E`, and so it is
only a rational form of the equality of Kottwitz invariants.

## Main definitions

* `BialgHom.towerWeightFiltration`: the weight filtration of `l` on `K ⊗[L] (L ⊗[E] V)`.
* `TauCeti.IsWeaklyAdmissiblePair`: weakly admissible pairs.

## Main results

* `BialgHom.towerWeightFiltration_eq_span`: the filtration from a basis of `L ⊗[E] V` whose
  extension to `K` consists of weight vectors.
* `BialgHom.towerWeightFiltration_antitone`, `BialgHom.eventually_towerWeightFiltration_eq_bot`: the
  filtration is decreasing, and it vanishes in large degrees if `V` is finite-dimensional.
* `BialgHom.towerWeightFiltration_conjCocharacter`: the filtration of a conjugate cocharacter.
* `TauCeti.IsWeaklyAdmissiblePair.isWeaklyAdmissible`: the condition for every finite-dimensional
  representation, if `σ` preserves `v`. The definition uses only the representations on `E ^ n`.
* `TauCeti.IsWeaklyAdmissiblePair.conj`, `TauCeti.isWeaklyAdmissiblePair_conj_iff`,
  `TauCeti.isWeaklyAdmissiblePair_conjCocharacter_iff_of_mem_parabolic`: invariance under
  conjugation.
* `TauCeti.IsWeaklyAdmissiblePair.mapDomain`: functoriality in the group.
* `TauCeti.IsWeaklyAdmissiblePair.eq_neg_log_of_groupLike`: the necessary condition on characters.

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

namespace BialgHom

variable {E : Type*} (L : Type*) {K H : Type*} [Field E] [Field L] [Algebra E L] [Field K]
  [Algebra E K] [Algebra L K] [IsScalarTower E L K]

section Bialgebra

variable [Semiring H] [Bialgebra E H] (l : K ⊗[E] H →ₐc[K] LaurentPolynomial K) (V : Type*)
  [AddCommGroup V] [Module E V] [Comodule E H V]

/-- The weight filtration of a cocharacter `l` over `K` on `K ⊗[L] (L ⊗[E] V)`, for a representation
`V` over `E`: the preimage of its weight filtration on `K ⊗[E] V`. -/
noncomputable def towerWeightFiltration (i : ℤ) : Submodule K (K ⊗[L] (L ⊗[E] V)) :=
  (l.weightFiltration (K ⊗[E] V) i).comap
    (TensorProduct.AlgebraTensorModule.cancelBaseChange E L K K V).toLinearMap

variable {L V}

/-- An element lies in step `i` if and only if its image in `K ⊗[E] V` lies in step `i` of the
weight filtration of `l`. -/
@[simp]
theorem mem_towerWeightFiltration {i : ℤ} {x : K ⊗[L] (L ⊗[E] V)} :
    x ∈ l.towerWeightFiltration L V i ↔
      TensorProduct.AlgebraTensorModule.cancelBaseChange E L K K V x ∈
        l.weightFiltration (K ⊗[E] V) i :=
  Iff.rfl

variable (L V) in
/-- The filtration is decreasing. -/
theorem towerWeightFiltration_antitone : Antitone (l.towerWeightFiltration L V) :=
  fun _ _ h ↦ Submodule.comap_mono (l.weightFiltration_antitone _ h)

variable (L V) in
/-- On a finite-dimensional representation the filtration vanishes in large degrees. -/
theorem eventually_towerWeightFiltration_eq_bot [FiniteDimensional E V] :
    ∀ᶠ i in Filter.atTop, l.towerWeightFiltration L V i = ⊥ := by
  filter_upwards [l.eventually_weightFiltration_eq_bot (K ⊗[E] V)] with i hi
  rw [towerWeightFiltration, hi, Submodule.comap_bot, LinearEquiv.ker]

/-- **The filtration in a basis.** Let `e` be a basis of `L ⊗[E] V` such that the image of `e j` in
`K ⊗[E] V` has weight `w j`. Then step `i` is spanned by the `e j` with `i ≤ w j`. -/
theorem towerWeightFiltration_eq_span {ι : Type*} (e : Basis ι L (L ⊗[E] V)) {w : ι → ℤ}
    (he : ∀ j, (IsScalarTower.toAlgHom E L K).toLinearMap.rTensor V (e j) ∈
      l.cocharacterWeightSpace (K ⊗[E] V) (w j)) (i : ℤ) :
    l.towerWeightFiltration L V i = Submodule.span K (e.baseChange K '' {j | i ≤ w j}) := by
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange E L K K V
  have hc (j : ι) : (e.baseChange K).map c j =
      (IsScalarTower.toAlgHom E L K).toLinearMap.rTensor V (e j) := by
    simp [c, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor]
  ext x
  rw [mem_towerWeightFiltration, ((e.baseChange K).map c).weightFiltration_eq_span l
    fun j ↦ by rw [hc]; exact he j, Basis.mem_span_image, Basis.mem_span_image, Basis.map_repr]
  simp [c]

/-- The filtration on a subrepresentation is induced by the filtration on the representation. -/
theorem towerWeightFiltration_eq_comap_of_injective {W : Type*} [AddCommGroup W] [Module E W]
    [Comodule E H W] (f : Comodule.Hom E H V W) (hf : Function.Injective f) (i : ℤ) :
    l.towerWeightFiltration L V i =
      (l.towerWeightFiltration L W i).comap ((f.toLinearMap.baseChange L).baseChange K) := by
  have hinj : Function.Injective (f.baseChange K) := by
    rw [← Comodule.Hom.coe_toLinearMap, Comodule.Hom.baseChange_toLinearMap]
    exact (LinearMap.baseChange_injective_iff E V).2 hf
  have hcomm : (TensorProduct.AlgebraTensorModule.cancelBaseChange E L K K W).toLinearMap ∘ₗ
      (f.toLinearMap.baseChange L).baseChange K = f.toLinearMap.baseChange K ∘ₗ
        (TensorProduct.AlgebraTensorModule.cancelBaseChange E L K K V).toLinearMap := by
    ext; simp
  rw [towerWeightFiltration, towerWeightFiltration, ← Submodule.comap_comp, hcomm,
    l.weightFiltration_eq_comap_of_injective (f.baseChange K) hinj, Submodule.comap_comp,
    Comodule.Hom.baseChange_toLinearMap]

/-- The filtration on the restriction of a representation along a homomorphism of groups is that of
the composite cocharacter. -/
@[simp]
theorem towerWeightFiltration_corestrict {H' : Type*} [Semiring H'] [Bialgebra E H']
    (l : K ⊗[E] H' →ₐc[K] LaurentPolynomial K) (φ : H →ₐc[E] H') (i : ℤ) :
    (letI : Comodule E H' V := Comodule.Corestrict φ.toCoalgHom
     l.towerWeightFiltration L V i) =
      (l.comp (Bialgebra.TensorProduct.map (.id K K) φ)).towerWeightFiltration L V i := by
  let : Comodule E H' V := Comodule.Corestrict φ.toCoalgHom
  rw [towerWeightFiltration, towerWeightFiltration, ← weightFiltration_corestrict,
    Comodule.baseChange_corestrict]
  -- `(Bialgebra.TensorProduct.map (.id K K) φ).toCoalgHom` unfolds to the tensor product of the
  -- underlying morphisms of coalgebras
  rfl

end Bialgebra

section HopfAlgebra

variable {L} {V : Type*} [CommSemiring H] [HopfAlgebra E H]
  (l : K ⊗[E] H →ₐc[K] LaurentPolynomial K) [AddCommGroup V] [Module E V] [Comodule E H V]

/-- **The filtration of a conjugate cocharacter.** For `g ∈ G(L)`, step `i` of the filtration of the
conjugate of `l` by `g` is the image under `g` of step `i` of the filtration of `l`. It is written
here as the preimage under the inverse of `g`. -/
theorem towerWeightFiltration_conjCocharacter (g : WithConv (H →ₐ[E] L)) (i : ℤ) :
    (l.conjCocharacter (AlgHom.baseChangePointsMulEquiv (K := K)
        (AlgHom.mapValue (IsScalarTower.toAlgHom E L K) g))).towerWeightFiltration L V i =
      (l.towerWeightFiltration L V i).comap
        ((Comodule.pointsAction V g).symm.baseChange L K _ _).toLinearMap := by
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange E L K K V
  let g' := AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom E L K) g
  -- Cancelling the base change carries the action of `g` to that of its image in `G(K)`.
  have hc (y : K ⊗[L] (L ⊗[E] V)) :
      c ((Comodule.endOfPoint V g.ofConv).baseChange K y) =
        Comodule.endOfPoint V g'.ofConv (c y) := by
    have h : c.toLinearMap ∘ₗ (Comodule.endOfPoint V g.ofConv).baseChange K =
        Comodule.endOfPoint V g'.ofConv ∘ₗ c.toLinearMap := by
      ext v
      have := LinearMap.congr_fun (Comodule.rTensor_comp_endOfPoint V
        (IsScalarTower.toAlgHom E L K) g.ofConv) (1 ⊗ₜ v)
      simpa [c, g', TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor]
        using this
    exact LinearMap.congr_fun h y
  ext x
  obtain ⟨y, rfl⟩ := ((Comodule.pointsAction V g).baseChange L K _ _).surjective x
  have hy : (Comodule.pointsAction V g).baseChange L K _ _ y =
      (Comodule.endOfPoint V g.ofConv).baseChange K y := by
    rw [← Comodule.pointsAction_toLinearMap, ← LinearEquiv.coe_baseChange,
      LinearEquiv.coe_toLinearMap]
  have hinj := (Representation.apply_bijective (Comodule.basePointsRepresentation
    (H := K ⊗[E] H) (K ⊗[E] V)) (AlgHom.baseChangePointsMulEquiv (K := K) g')).injective
  have hsymm : (Comodule.pointsAction V g).symm.baseChange L K _ _
      ((Comodule.pointsAction V g).baseChange L K _ _ y) = y :=
    ((Comodule.pointsAction V g).baseChange L K _ _).symm_apply_apply y
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, hsymm, hy, mem_towerWeightFiltration,
    mem_towerWeightFiltration, hc, ← map_weightFiltration_basePointsRepresentation,
    ← Comodule.basePointsRepresentation_baseChangePointsMulEquiv]
  exact ⟨fun ⟨_, hz, h⟩ ↦ hinj h ▸ hz, fun hz ↦ ⟨_, hz, rfl⟩⟩

/-- Conjugating `l` by a point of its parabolic subgroup `P(l)` does not change the filtration. -/
theorem towerWeightFiltration_conjCocharacter_of_mem_parabolic
    {p : WithConv (K ⊗[E] H →ₐ[K] K)} (hp : p ∈ Cocharacter.parabolic K l) (i : ℤ) :
    (l.conjCocharacter p).towerWeightFiltration L V i = l.towerWeightFiltration L V i := by
  rw [towerWeightFiltration, towerWeightFiltration,
    l.weightFiltration_conjCocharacter_of_mem_parabolic hp]

end HopfAlgebra

end BialgHom

namespace TauCeti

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
  have he (j) : e j = 1 ⊗ₜ 1 := by simp [e]
  have hFil : HasFiltrationType (l.towerWeightFiltration L E) fun _ : Unit ↦ n := by
    rw [funext (l.towerWeightFiltration_eq_span e (w := fun _ ↦ n) fun j ↦ ?_)]
    · exact (e.baseChange K).hasFiltrationType_span _
    · rw [he, LinearMap.rTensor_tmul, l.mem_cocharacterWeightSpace, Comodule.baseChange_coact,
        Comodule.baseChangeCoact_tmul, Comodule.groupLike_coact_apply]
      simp [hn]
  have hWA := (h.isWeaklyAdmissible hv E).hodgeNumber_eq
  rw [hFil.hodgeNumber_eq, LinearMap.newtonNumber_eq_neg_log (σ := (σ : L →+* L)) hv _ e] at hWA
  have hdet : e.toMatrix (Comodule.semilinearEndOfPoint E σ b ∘ e) () () = b.ofConv χ.val := by
    simp [Basis.toMatrix_apply, e, Comodule.endOfPoint_groupLike]
  simpa [Matrix.det_unique, hdet] using hWA

end IsWeaklyAdmissiblePair

end Bialgebra

section HopfAlgebra

variable [CommSemiring H] [HopfAlgebra E H] {v : Valuation L ℤᵐ⁰} {σ : L →ₐ[E] L}
  {b : WithConv (H →ₐ[E] L)} {l : K ⊗[E] H →ₐc[K] LaurentPolynomial K}

namespace IsWeaklyAdmissiblePair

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
theorem isWeaklyAdmissiblePair_conjCocharacter_iff_of_mem_parabolic
    {p : WithConv (K ⊗[E] H →ₐ[K] K)} (hp : p ∈ Cocharacter.parabolic K l) :
    IsWeaklyAdmissiblePair v σ b (l.conjCocharacter p) ↔ IsWeaklyAdmissiblePair v σ b l := by
  simp only [isWeaklyAdmissiblePair_iff,
    funext (l.towerWeightFiltration_conjCocharacter_of_mem_parabolic hp)]

end HopfAlgebra

end TauCeti
