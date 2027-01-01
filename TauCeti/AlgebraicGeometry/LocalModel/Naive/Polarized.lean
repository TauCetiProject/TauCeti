/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.Naive.GenericFiber
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.ConjugatePairing
public import TauCeti.AlgebraicGeometry.Grassmannian.Isotropic.Smooth

/-!
# The generic fibre of a naive local model of PEL type

Let `D` be a naive local model datum with duality conditions, coming from an order `O` with
involution which acts on a self-dual periodic lattice chain. Over a field `K` which splits the
algebra `O ⊗ ℚ`, the datum is split in the sense of
`TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplit`: the algebra becomes a product of matrix
algebras, and the module of the chain a sum over the factors `j` of copies of a space `W`. The
involution permutes the factors through an involution `σ`, and the pairings of the chain pair the
`j`th summand with the `σ j`th one. By Morita equivalence they come from bilinear forms `ψ j` on
`W`. `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplitPolarized` records this shape over any base
ring.

In these coordinates a point of the naive local model is a family of submodules `P j` of `W` with
quotients of the prescribed ranks `d j`, such that `P j` and `P (σ j)` are orthogonal for `ψ j`
(`TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplitPolarized.isPoint_iff`). Under the conditions
`TauCeti.AlgebraicGeometry.IsConjugatePairing` on the pairs `j ≠ σ j` (perfect forms and
complementary ranks), and for `W` finite projective, the naive local model is therefore a product of

* the isotropic Grassmannian of `ψ j` for each factor `j` fixed by the involution;
* the Grassmannian of quotients of `W` of rank `d j` for one factor `j` out of each pair of factors
  exchanged by the involution.

If moreover the forms at the fixed factors are symplectic, with `W` of rank `2 * d j`, the first
factors are Lagrangian Grassmannians and the model is smooth. This covers the symplectic and the
unitary types. Fixed factors with a symmetric form are covered by the description as a product, but
their smoothness is not treated here.

As in `TauCeti.AlgebraicGeometry.LocalModel.Naive.GenericFiber`, all the matrix algebras have the
same size and the same multiplicity space `W`. That a PEL datum gives a split datum of this shape
over a splitting field is not proved here; it is a hypothesis on the coordinates.

## Conventions

The Grassmannian parametrizes quotients, and a point is recorded by its kernel. The orthogonality
conditions are conditions on the kernels.

## Main definitions

The description of the points, the two descriptions of the scheme and that of its fibre assume that
there is at least one duality condition and that the matrix algebras have size at least one.

* `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplitPolarized`: split data with forms.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplitPolarized.conjugatePairingSchemeIso`: the
  naive local model as the scheme of families paired by the involution.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplitPolarized.isLimitFan`: the naive local model as
  a product of isotropic and of ordinary Grassmannians, under
  `TauCeti.AlgebraicGeometry.IsConjugatePairing` and for `W` finite projective.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.selfDualDatum`: the datum of one self-dual lattice.

## Main results

* `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplitPolarized.isPoint_iff`: the points.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplitPolarized.smooth_scheme_hom`: smoothness, under
  `TauCeti.AlgebraicGeometry.IsConjugatePairing` and for `W` finite projective, if the forms at the
  fixed factors are symplectic.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplitPolarized.isPullback_conjugatePairingScheme`
  and `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsSplitPolarized.smooth_pullback_snd`: the fibre of
  a naive local model over an algebra which splits the datum, and its smoothness under the same
  conditions.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.smooth_scheme_hom_selfDualDatum`: the naive local model
  of one self-dual symplectic lattice is smooth over the whole base.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27.
* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207 (2020), Definition 21.6.8.
* G. Pappas, M. Rapoport, U. Smithling, *Local models of Shimura varieties, I. Geometry and
  combinatorics*, Handbook of moduli III (2013), for naive local models and their generic fibres.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module Module.Grassmannian
open scoped Matrix.Module Module.Grassmannian

namespace TauCeti.AlgebraicGeometry.NaiveModelDatum

variable {R M W : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
  {n s : ℕ} {κ τ β m : Type*} [Fintype κ] [Fintype m] [DecidableEq m]

/-- **Split naive local model data with forms.** The datum is split in the coordinates `e i`, and
every form pairs the `j`th summand `m → W` of its first argument, after the action of a unit of the
product of matrix algebras, with the `σ j`th summand of its second argument, through the bilinear
form `ψ j` on `W`. The map `σ` and the forms `ψ j` are the same for all duality conditions. -/
structure IsSplitPolarized (D : NaiveModelDatum R M n κ τ β) (e : Fin n → M ≃ₗ[R] (Fin s → m → W))
    (ρ : κ → Fin s → Matrix m m R) (d : Fin s → ℕ) (σ : Fin s → Fin s)
    (ψ : Fin s → LinearMap.BilinForm R W) : Prop extends D.IsSplit e ρ d where
  /-- The forms of the datum are the forms `ψ j` in the coordinates, up to a unit. -/
  exists_unit_form (b : β) : ∃ u : (Fin s → Matrix m m R)ˣ, ∀ x y,
    D.form b x y = ∑ j, ∑ a, ψ j (((u : Fin s → Matrix m m R) • e (D.left b) x) j a)
      (e (D.right b) y (σ j) a)

namespace IsSplitPolarized

variable {D : NaiveModelDatum R M n κ τ β} {e : Fin n → M ≃ₗ[R] (Fin s → m → W)}
  {ρ : κ → Fin s → Matrix m m R} {d : Fin s → ℕ} {σ : Fin s → Fin s}
  {ψ : Fin s → LinearMap.BilinForm R W}
  {A : Type u} [CommRing A] [Algebra R A] [Nonempty m] [Nonempty β]

/-- If there is at least one duality condition and `m` is nonempty, the isotypic points attached to
a family `P` satisfy the duality conditions exactly when `P j` and `P (σ j)` are orthogonal for
`ψ j`, for every `j`. -/
theorem forall_form_eq_zero_iff (h : D.IsSplitPolarized e ρ d σ ψ)
    (P : ∀ j, G(d j, A ⊗[R] W; A)) :
    (∀ b, ∀ x ∈ (isotypicPoint (e (D.left b)) h.rank_eq P).toSubmodule,
        ∀ y ∈ (isotypicPoint (e (D.right b)) h.rank_eq P).toSubmodule,
          (D.form b).baseChange A x y = 0) ↔
      ∀ j, ∀ x ∈ (P j).toSubmodule, ∀ y ∈ (P (σ j)).toSubmodule, (ψ j).baseChange A x y = 0 := by
  have key (b : β) := (h.exists_unit_form b).elim fun _ hu ↦
    forall_mem_isotypicPoint_baseChange_eq_zero_iff hu h.rank_eq h.rank_eq P P
  exact (forall_congr' key).trans (forall_const β)

omit [Fintype κ] [Nonempty m] in
/-- A chain with a duality condition has at least one step. -/
private theorem neZero_of_nonempty (D : NaiveModelDatum R M n κ τ β) : NeZero n :=
  .of_pos (D.left (Classical.arbitrary β)).pos

/-- **The points of the naive local model of a split datum with forms** are the families of isotypic
points attached to one family `P` of points of the Grassmannians of `W`, the same for all steps,
such that `P j` and `P (σ j)` are orthogonal for `ψ j`, for every `j`. Here there is at least one
duality condition and `m` is nonempty. -/
theorem isPoint_iff (h : D.IsSplitPolarized e ρ d σ ψ) (N : Fin n → G(D.rank, A ⊗[R] M; A)) :
    D.IsPoint N ↔ ∃ P : ∀ j, G(d j, A ⊗[R] W; A),
      (∀ j, ∀ x ∈ (P j).toSubmodule, ∀ y ∈ (P (σ j)).toSubmodule,
        (ψ j).baseChange A x y = 0) ∧ N = fun i ↦ isotypicPoint (e i) h.rank_eq P := by
  have := neZero_of_nonempty D
  constructor
  · intro hN
    obtain ⟨P, rfl⟩ := h.exists_isotypicPoint_eq hN
    exact ⟨P, (h.forall_form_eq_zero_iff P).1 ((h.isPoint_isotypicPoint_iff P).1 hN), rfl⟩
  · rintro ⟨P, hP, rfl⟩
    exact (h.isPoint_isotypicPoint_iff P).2 ((h.forall_form_eq_zero_iff P).2 hP)

/-- **The naive local model of a split datum with forms** is the scheme of families of quotients of
`W` of ranks `d j` whose kernels at `j` and `σ j` are orthogonal for `ψ j`, if there is at least one
duality condition and `m` is nonempty. A family is sent to its isotypic point in each step of the
chain (`homEquiv_comp_conjugatePairingSchemeIso_hom`). -/
noncomputable def conjugatePairingSchemeIso (h : D.IsSplitPolarized e ρ d σ ψ) :
    conjugatePairingScheme R W d σ ψ ≅ D.scheme :=
  have := neZero_of_nonempty D
  isoOfPoints (fun A _ _ ↦ conjugatePairingSchemeHomEquiv.trans <|
      (Equiv.subtypeEquivRight fun P ↦ (h.forall_form_eq_zero_iff P).symm).trans (h.pointsEquiv A))
    fun _ _ _ _ _ _ f g g' hg i ↦ by
      simp only [Equiv.trans_apply, IsSplit.coe_pointsEquiv_apply,
        Equiv.subtypeEquivRight_apply_coe, map_isotypicPoint,
        ← funext (conjugatePairingSchemeHomEquiv_apply_of_comp f g g' hg)]

/-- **The isomorphism on points.** -/
@[simp]
theorem homEquiv_comp_conjugatePairingSchemeIso_hom (h : D.IsSplitPolarized e ρ d σ ψ)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      conjugatePairingScheme R W d σ ψ) (i : Fin n) :
    (homEquiv (g ≫ h.conjugatePairingSchemeIso.hom)).val i =
      isotypicPoint (e i) h.rank_eq (conjugatePairingSchemeHomEquiv g).val := by
  simp [conjugatePairingSchemeIso]

section Product

variable [Module.Finite R W] [Module.Projective R W]

/-- **The naive local model of a split datum with forms is a product** over the base, if `W` is
finite projective and, at the factors exchanged by `σ`, the forms are perfect and the ranks
complementary (`IsConjugatePairing`). The factors of the product are the isotropic Grassmannians of
`ψ j` for the factors `j` fixed by `σ`, and the Grassmannians of quotients of `W` of rank `d j` for
the factors `j ∈ T`, one out of each pair exchanged by `σ`. Here there is at least one duality
condition and `m` is nonempty. -/
noncomputable def isLimitFan (h : D.IsSplitPolarized e ρ d σ ψ) (hψ : IsConjugatePairing d σ ψ)
    {T : Set (Fin s)} (hT : ∀ j, j ∈ T ↔ σ j ≠ j ∧ σ j ∉ T) :
    IsLimit (Fan.mk D.scheme fun i ↦
      h.conjugatePairingSchemeIso.inv ≫ conjugatePairingProj d σ ψ T i) :=
  (isLimitConjugatePairingFan hψ hT).ofIsoLimit <|
    Fan.ext h.conjugatePairingSchemeIso fun i ↦ by simp

omit [Nonempty m] [Nonempty β] in
/-- **Smoothness.** Let `W` be finite projective and suppose that, at the factors exchanged by `σ`,
the forms are perfect and the ranks complementary (`IsConjugatePairing`). The naive local model of a
split datum with forms is smooth over the base if, for every factor `j` fixed by `σ`, the form `ψ j`
has a symplectic basis with `2 * d j` elements. -/
theorem smooth_scheme_hom (h : D.IsSplitPolarized e ρ d σ ψ) (hψ : IsConjugatePairing d σ ψ)
    (hJ : ∀ j, σ j = j →
      ∃ b : Basis (Fin (d j) ⊕ Fin (d j)) R W, (ψ j).toMatrix b = Matrix.J (Fin (d j)) R) :
    Smooth D.scheme.hom := by
  obtain hβ | hβ := isEmpty_or_nonempty β
  · exact h.toIsSplit.smooth_scheme_hom
  obtain hm | hm := isEmpty_or_nonempty m
  · have := h.isIso_scheme_hom (.inl hm)
    infer_instance
  have := smooth_conjugatePairingScheme_hom hψ fun j hj ↦
    have ⟨_, hb⟩ := hJ j hj
    (smoothOfRelativeDimension_schemeIsotropicLocus_of_toMatrix_eq_J hb).smooth
  rw [← Over.w h.conjugatePairingSchemeIso.inv]
  infer_instance

end Product

/-- **The fibre of a naive local model with forms over a splitting algebra.** Let `D` be a datum
over `R` whose base change to the `R`-algebra `K` is split with forms `ψ j`. The fibre product of
the naive local model of `D` with `Spec K` over `Spec R` is the scheme of families of quotients of
the `K`-module `W` of ranks `d j` whose kernels at `j` and `σ j` are orthogonal for `ψ j`, if there
is at least one duality condition and `m` is nonempty. For `R` a discrete valuation ring and `K` its
fraction field, this is the generic fibre. -/
theorem isPullback_conjugatePairingScheme {K : Type u} [CommRing K] [Algebra R K] {W : Type u}
    [AddCommGroup W] [Module K W] {e : Fin n → K ⊗[R] M ≃ₗ[K] (Fin s → m → W)}
    {ρ : κ → Fin s → Matrix m m K} {ψ : Fin s → LinearMap.BilinForm K W}
    (h : (D.baseChange K).IsSplitPolarized e ρ d σ ψ) :
    IsPullback (h.conjugatePairingSchemeIso.hom.left ≫ D.baseChangeHom K)
      (conjugatePairingScheme K W d σ ψ).hom D.scheme.hom (Spec.algebraMap R K) :=
  (D.isPullback_baseChangeHom K).of_iso
    ((Over.forget _).mapIso h.conjugatePairingSchemeIso).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

omit [Nonempty m] [Nonempty β] in
/-- **Smoothness of the fibre over a splitting algebra.** Let `D` be a datum over `R` whose base
change to the `R`-algebra `K` is split with forms `ψ j`, with `W` finite projective over `K`.
Suppose that at the factors exchanged by `σ` the forms are perfect and the ranks complementary
(`IsConjugatePairing`), and that for every factor `j` fixed by `σ` the form `ψ j` has a symplectic
basis with `2 * d j` elements. Then the fibre of the naive local model of `D` over `Spec K` is
smooth. The naive local model itself need not be smooth or flat over `R`. -/
theorem smooth_pullback_snd {K : Type u} [CommRing K] [Algebra R K] {W : Type u}
    [AddCommGroup W] [Module K W] [Module.Finite K W] [Module.Projective K W]
    {e : Fin n → K ⊗[R] M ≃ₗ[K] (Fin s → m → W)}
    {ρ : κ → Fin s → Matrix m m K} {ψ : Fin s → LinearMap.BilinForm K W}
    (h : (D.baseChange K).IsSplitPolarized e ρ d σ ψ) (hψ : IsConjugatePairing d σ ψ)
    (hJ : ∀ j, σ j = j →
      ∃ b : Basis (Fin (d j) ⊕ Fin (d j)) K W, (ψ j).toMatrix b = Matrix.J (Fin (d j)) K) :
    Smooth (pullback.snd D.scheme.hom (Spec.algebraMap R K)) := by
  have := h.smooth_scheme_hom hψ hJ
  rw [← (D.isPullback_baseChangeHom K).isoPullback_inv_snd]
  infer_instance

end IsSplitPolarized

/-! ### One self-dual lattice -/

/-- The datum of one lattice `M` with a form `ω`, on which the order acts by scalars. The quotients
have rank `d`. -/
noncomputable def selfDualDatum (ω : LinearMap.BilinForm R M) (d : ℕ) :
    NaiveModelDatum R M 1 Unit Empty Unit where
  rank := d
  src := Empty.elim
  tgt := Empty.elim
  trans := Empty.elim
  act _ _ := 1
  left _ := 0
  right _ := 0
  form _ := ω
  detPoly := MvPolynomial.X () ^ d

section SelfDualDatum

variable (ω : LinearMap.BilinForm R M) (d : ℕ)

@[simp]
theorem selfDualDatum_rank : (selfDualDatum ω d).rank = d :=
  (rfl)

@[simp]
theorem selfDualDatum_act (i : Fin 1) (k : Unit) : (selfDualDatum ω d).act i k = 1 :=
  (rfl)

@[simp]
theorem selfDualDatum_left (b : Unit) : (selfDualDatum ω d).left b = 0 :=
  (rfl)

@[simp]
theorem selfDualDatum_right (b : Unit) : (selfDualDatum ω d).right b = 0 :=
  (rfl)

@[simp]
theorem selfDualDatum_form (b : Unit) : (selfDualDatum ω d).form b = ω :=
  (rfl)

@[simp]
theorem selfDualDatum_detPoly : (selfDualDatum ω d).detPoly = MvPolynomial.X () ^ d :=
  (rfl)

end SelfDualDatum

/-- The datum of one lattice with a form is split, with one factor, over any base. -/
theorem isSplitPolarized_selfDualDatum (ω : LinearMap.BilinForm R M) (d : ℕ) :
    (selfDualDatum ω d).IsSplitPolarized
      (fun _ ↦ (LinearEquiv.funUnique Unit R M).symm.trans
        (LinearEquiv.funUnique (Fin 1) R (Unit → M)).symm)
      (fun _ ↦ (1 : Fin 1 → Matrix Unit Unit R)) (fun _ ↦ d) id fun _ ↦ ω where
  span_eq_top := by
    refine Submodule.eq_top_iff'.2 fun x ↦
      (Submodule.mem_span_range_iff_exists_fun R).2 ⟨fun _ ↦ x 0 () (), ?_⟩
    ext i a b
    simp [Subsingleton.elim i 0]
  act_apply _ _ _ := by simp
  exists_unit_trans a := a.elim
  connected i j := Subsingleton.elim i j ▸ .refl _
  rank_eq := by simp
  detPoly_eq := by simp
  exists_unit_form _ := ⟨1, fun _ _ ↦ by simp⟩

/-- **Hyperspecial level in the symplectic case.** The naive local model of one self-dual lattice
with a symplectic form is smooth over the whole base. -/
theorem smooth_scheme_hom_selfDualDatum {ω : LinearMap.BilinForm R M} {d : ℕ}
    {b : Basis (Fin d ⊕ Fin d) R M} (hb : ω.toMatrix b = Matrix.J (Fin d) R) :
    Smooth (selfDualDatum ω d).scheme.hom :=
  have := Module.Finite.of_basis b
  have := Module.Projective.of_basis b
  (isSplitPolarized_selfDualDatum ω d).smooth_scheme_hom (.id _ _) fun _ _ ↦ ⟨b, hb⟩

end TauCeti.AlgebraicGeometry.NaiveModelDatum
