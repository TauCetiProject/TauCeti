/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Basic
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Pairing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Antidiagonal.Basic
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
public import TauCeti.RingTheory.Grassmannian.Dual
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# The incidence scheme of a standard self-dual symplectic lattice chain

Let `O` be a commutative ring with a nonzerodivisor `π` (in the application, a discrete valuation
ring and a uniformizer), let `e₀, …, e_{2m-1}` be the standard basis of `V = O[1/π]^(2m)`, and let
`Q` be the antidiagonal alternating form `TauCeti.JAntidiag m`, which pairs `e_k` with `e_{2m-1-k}`
to `1` for `k < m` and to `-1` for `k ≥ m`. The standard lattices
`Λ_j = π O e₀ ⊕ ⋯ ⊕ π O e_{j-1} ⊕ O e_j ⊕ ⋯ ⊕ O e_{2m-1}`, `0 ≤ j < 2m`, and their periodic
extension `Λ_{j + 2m} = π Λ_j` satisfy `Λ_j^∨ = Λ_{-j}` for the dual lattice
`Λ^∨ = {v | Q(Λ, v) ⊆ O}`. In the standard basis `π e₀, …, π e_{j-1}, e_j, …` of `Λ_j` and the
basis `π⁻¹` times the standard basis of `Λ_{2m - j}` of `Λ_{-j} = π⁻¹ Λ_{2m - j}`, the perfect
pairing `Λ_j × Λ_{-j} → O` has Gram matrix `Q` itself, for every `j`.

The definitions and results below are stated in these coordinates, in terms of the free modules
`O^(2m)`, the transitions of `TauCeti.AlgebraicGeometry.standardChainTransition` and the form `Q`.
They make sense for every commutative ring `O` and every element `π`. The interpretation by
lattices in `O[1/π]^(2m)` and their duals needs `π` to be a nonzerodivisor.

A standard periodic lattice chain is given by a strictly increasing `a : Fin r → Fin (2m)`, as in
`TauCeti.AlgebraicGeometry.standardChainScheme`, and it is self-dual when its set of lattice
indices is stable under `j ↦ -j` in `Fin (2m)`. The *symplectic incidence scheme* of the chain
(`TauCeti.AlgebraicGeometry.standardSymplecticChainScheme`) is the closed subscheme of the
incidence scheme of the chain, of quotient rank `m`, cut out by the annihilator conditions: for all
`i` and `j` with `a j = -a i`, the summands `F_i` and `F_j` are orthogonal for the base change of
`Q`, which in the coordinates above says that the summand of `Λ_{a i}` and the summand of its dual
lattice annihilate each other. It is the pairing scheme
(`TauCeti.AlgebraicGeometry.pairingScheme`) of these conditions, so the morphism forgetting them,
`TauCeti.AlgebraicGeometry.pairingSchemeι`, is a closed immersion into the incidence scheme of
the chain. When `O` is a discrete valuation ring and the chain is self-dual, this is the local
model of Rapoport and Zink of `GSp_{2m}` for the lattice chain and its minuscule cocharacter. Its
generic fibre is identified with the Lagrangian Grassmannian in
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Symplectic.GenericFiber`
(`TauCeti.AlgebraicGeometry.isIso_pullback_map_standardSymplecticChainProjection`). If the chain is
self-dual, the scheme is universally generalizing over `O`, and flat over a discrete valuation ring
if its special fibre is reduced, by
`TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Symplectic.Generalizing`
(`TauCeti.AlgebraicGeometry.universally_generalizingMap_standardSymplecticChainScheme_hom`,
`TauCeti.AlgebraicGeometry.flat_standardSymplecticChainScheme_hom_of_isReduced_specialFiber`).

The summands attached to dual lattices are not merely orthogonal: each is the orthogonal of the
other (`TauCeti.AlgebraicGeometry.standardSymplecticChain_toSubmodule_eq_orthogonal`), because
`Q` is a perfect pairing over every ring (`TauCeti.isPerfPair_toBilin'_JAntidiag`) and the two
summands have the complementary rank `m`. In particular the summand of a lattice of the chain
fixed by the duality `j ↦ -j`, that is `Λ₀` or `Λ_m`, is Lagrangian: it is its own orthogonal
(`TauCeti.AlgebraicGeometry.standardSymplecticChain_toSubmodule_eq_orthogonal_self`). Here `Λ₀` is
self-dual, while the dual of `Λ_m` is `Λ_{-m} = π⁻¹ Λ_m`.

## Main definitions

* `TauCeti.AlgebraicGeometry.standardSymplecticChainScheme O π m a`: the incidence scheme of the
  standard symplectic lattice chain `a` with its annihilator conditions.
* `TauCeti.AlgebraicGeometry.standardSymplecticChainSchemeHomEquivPi`: the affine points over `A` as
  families of points of `G(m, A^(2m); A)`.

## Main results

* `TauCeti.AlgebraicGeometry.coe_standardSymplecticChainSchemeHomEquivPi_apply` and
  `pairingSchemeHomEquiv_standardSymplecticChainSchemeHomEquivPi_symm_apply`:
  the passage to these coordinates and back transports each point along `A ⊗[R] R^(2m) ≃ A^(2m)`.
* `TauCeti.AlgebraicGeometry.SpecMap_comp_standardSymplecticChainSchemeHomEquivPi_symm_left`:
  base change in these coordinates applies the ring map to the vectors.
* `TauCeti.AlgebraicGeometry.standardSymplecticChainSchemeHomEquivFinOne`: for the chain of a
  single lattice fixed by the duality `j ↦ -j`, a self-dual periodic chain, the points are the
  Lagrangian points of `G(m, A^(2m); A)`.
* `TauCeti.AlgebraicGeometry.standardSymplecticChain_toSubmodule_eq_orthogonal`: the summands
  attached to dual lattices are each other's orthogonals.
* `TauCeti.AlgebraicGeometry.standardSymplecticChain_toSubmodule_eq_orthogonal_self`: the summand
  attached to a lattice fixed by the duality `j ↦ -j` is Lagrangian.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27.
* U. Görtz, *On the flatness of local models for the symplectic group*, Adv. Math. 176 (2003), §2,
  for the standard self-dual lattice chains and the symplectic local models.
* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), §2.3.4.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry Matrix Module.Grassmannian TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {r : ℕ} (R : Type u) [CommRing R] (π : R) (m : ℕ)

/-- The incidence scheme of the standard symplectic lattice chain `a`: the families of submodules
`F_i` of the base changes of `R^(2m)`, with finite projective quotients of rank `m`, such that the
`i`th transition of the chain maps `F_{i+1}` into `F_i`, cyclically, and such that `F_i` and `F_j`
are orthogonal for the antidiagonal form `TauCeti.JAntidiag m R` whenever `a j = -a i`, that is,
whenever `Λ_{a j}` represents the dual lattice `Λ_{a i}^∨ = Λ_{-a i}` of `Λ_{a i}` in the periodic
chain: `Λ_{-a i}` is `Λ_{a j}` if `a i = 0`, and `π⁻¹ Λ_{a j}` otherwise. -/
noncomputable abbrev standardSymplecticChainScheme (a : Fin r → Fin (m + m)) :
    Over (Spec (.of R)) :=
  pairingScheme R (Fin (m + m) → R) (fun _ ↦ m) (finRotate r) id (standardChainTransition R π a)
    (fun p : {p : Fin r × Fin r // a p.2 = -a p.1} ↦ p.val.1) (fun p ↦ p.val.2)
    fun _ ↦ toBilin' (JAntidiag m R)

variable {R π m}

section Coordinates

variable {A : Type u} [CommRing A] [Algebra R A] {a : Fin r → Fin (m + m)}

/-- **Points in coordinates.** Under `A ⊗[R] R^(2m) ≃ A^(2m)`, the affine points of the symplectic
incidence scheme over `A` are the families of points `F_i` of `G(m, A^(2m); A)` such that the `i`th
transition of the chain over `A` maps `F_{i+1}` into `F_i`, cyclically, and such that `F_i` and
`F_j` are orthogonal for the antidiagonal form over `A` whenever `a j = -a i`. -/
noncomputable def standardSymplecticChainSchemeHomEquivPi :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
        standardSymplecticChainScheme R π m a) ≃
      {N : Fin r → G(m, Fin (m + m) → A; A) //
        (∀ i, ∀ x ∈ (N (finRotate r i)).toSubmodule,
          standardChainDiag (algebraMap R A π) a i * x ∈ (N i).toSubmodule) ∧
        ∀ i j, a j = -a i → ∀ x ∈ (N i).toSubmodule, ∀ y ∈ (N j).toSubmodule,
          toBilin' (JAntidiag m A) x y = 0} :=
  pairingSchemeHomEquiv.trans <| Equiv.subtypeEquiv
    (Equiv.piCongrRight fun _ ↦ (piScalarRight R A A (Fin (m + m))).grassmannianCongr) fun N ↦ by
      simp only [Equiv.piCongrRight_apply, Pi.map_apply, le_iff_mem_imp_mem,
        LinearEquiv.toSubmodule_grassmannianCongr_apply, Submodule.mem_map,
        LinearEquiv.coe_toLinearMap, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        Subtype.forall, Prod.forall, ← piScalarRight_baseChange_standardChainTransition,
        EmbeddingLike.apply_eq_iff_eq, exists_eq_right, baseChange_toBilin'_JAntidiag_apply, id_eq]

/-- The points in coordinates attached to an affine point are the images of its points under
`A ⊗[R] R^(2m) ≃ A^(2m)`. -/
@[simp]
theorem coe_standardSymplecticChainSchemeHomEquivPi_apply
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardSymplecticChainScheme R π m a) (i : Fin r) :
    (standardSymplecticChainSchemeHomEquivPi g).val i =
      (piScalarRight R A A (Fin (m + m))).grassmannianCongr ((pairingSchemeHomEquiv g).val i) :=
  (rfl)

/-- The points of the affine point attached to a family in coordinates are the images of its members
under `A^(2m) ≃ A ⊗[R] R^(2m)`. -/
@[simp]
theorem pairingSchemeHomEquiv_standardSymplecticChainSchemeHomEquivPi_symm_apply
    {N : Fin r → G(m, Fin (m + m) → A; A)} (hN) (i : Fin r) :
    (pairingSchemeHomEquiv
        (standardSymplecticChainSchemeHomEquivPi (R := R) (π := π) (a := a).symm ⟨N, hN⟩)).val i =
      (piScalarRight R A A (Fin (m + m))).symm.grassmannianCongr (N i) := by
  rw [← LinearEquiv.grassmannianCongr_symm, Equiv.eq_symm_apply,
    ← coe_standardSymplecticChainSchemeHomEquivPi_apply, Equiv.apply_symm_apply]

/-- **Naturality.** Let `f : A →ₐ[R] B`, and let `N` and `N'` be families of points in coordinates
over `A` and `B`. If `f` maps the vectors of `N i` into `N' i` for every `i`, then the affine
point attached to `N'` is the base change along `f` of the one attached to `N`. -/
theorem SpecMap_comp_standardSymplecticChainSchemeHomEquivPi_symm_left {B : Type u} [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) {N : Fin r → G(m, Fin (m + m) → A; A)} {hN}
    {N' : Fin r → G(m, Fin (m + m) → B; B)} {hN'}
    (h : ∀ i, ∀ x ∈ (N i).toSubmodule, f ∘ x ∈ (N' i).toSubmodule) :
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫
        (standardSymplecticChainSchemeHomEquivPi (R := R) (π := π) (a := a).symm ⟨N, hN⟩).left =
      (standardSymplecticChainSchemeHomEquivPi (R := R) (π := π) (a := a).symm ⟨N', hN'⟩).left := by
  refine pairingScheme_hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, Over.w, Over.w]
    simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, f.comp_algebraMap]
  · rw [Category.assoc, ← toSchemeHom_pairingSchemeHomEquiv_apply,
      ← toSchemeHom_pairingSchemeHomEquiv_apply, ← toSchemeHom_map,
      pairingSchemeHomEquiv_standardSymplecticChainSchemeHomEquivPi_symm_apply,
      pairingSchemeHomEquiv_standardSymplecticChainSchemeHomEquivPi_symm_apply]
    refine congrArg _ (eq_of_le ?_)
    rw [map_toSubmodule_eq_span, Submodule.span_le, LinearEquiv.toSubmodule_grassmannianCongr_apply,
      LinearEquiv.toSubmodule_grassmannianCongr_apply]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨f ∘ x, h i x hx, (piScalarRight R B B _).injective ?_⟩
    simpa [-piScalarRight_apply] using
      (piScalarRight_rTensor A f.toLinearMap ((piScalarRight R A A _).symm x)).symm

end Coordinates

/-- **The summands of dual lattices are each other's orthogonals.** For an affine point of the
symplectic incidence scheme over `A` and lattice indices with `a j = -a i`, the summand `F_j` is
the orthogonal of `F_i` for the base change of the antidiagonal form. -/
theorem standardSymplecticChain_toSubmodule_eq_orthogonal {A : Type u} [CommRing A] [Algebra R A]
    {a : Fin r → Fin (m + m)}
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardSymplecticChainScheme R π m a) {i j : Fin r} (hij : a j = -a i) :
    ((pairingSchemeHomEquiv g).val j).toSubmodule =
      ((toBilin' (JAntidiag m R)).baseChange A).orthogonal
        ((pairingSchemeHomEquiv g).val i).toSubmodule := by
  -- the base change of `R^(2m)` is free of rank `m + m`
  have hrank (p : PrimeSpectrum A) :
      Module.rankAtStalk (R := A) (A ⊗[R] (Fin (m + m) → R)) p = m + m :=
    (Module.rankAtStalk_baseChange p).trans (Module.rankAtStalk_fin_fun _ _)
  rw [← toSubmodule_orthogonal hrank,
    (eq_orthogonal_iff hrank _ _ _).mpr ((pairingSchemeHomEquiv g).property.2 ⟨(i, j), hij⟩)]

/-- **The summand of a lattice fixed by the duality is Lagrangian.** For an affine point of the
symplectic incidence scheme over `A` and a lattice index with `a i = -a i`, that is `a i = 0` or
`a i = m` (`Λ₀` is self-dual and `Λ_m^∨ = π⁻¹ Λ_m`), the summand `F_i` is its own orthogonal for
the base change of the antidiagonal form. -/
theorem standardSymplecticChain_toSubmodule_eq_orthogonal_self {A : Type u} [CommRing A]
    [Algebra R A] {a : Fin r → Fin (m + m)}
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardSymplecticChainScheme R π m a) {i : Fin r} (hi : a i = -a i) :
    ((pairingSchemeHomEquiv g).val i).toSubmodule =
      ((toBilin' (JAntidiag m R)).baseChange A).orthogonal
        ((pairingSchemeHomEquiv g).val i).toSubmodule :=
  standardSymplecticChain_toSubmodule_eq_orthogonal g hi

/-- **A single lattice fixed by the duality gives the Lagrangian points.** For the chain of one
lattice with `a 0 = -a 0`, that is `Λ₀` or `Λ_m`, which is self-dual as a periodic chain, the affine
points of the symplectic incidence scheme over `A` are the points of `G(m, A^(2m); A)` that are
isotropic for the base change of the antidiagonal form; the periodicity condition is vacuous
because the only transition is multiplication by `π`. -/
noncomputable def standardSymplecticChainSchemeHomEquivFinOne {A : Type u} [CommRing A]
    [Algebra R A] {a : Fin 1 → Fin (m + m)} (ha : a 0 = -a 0) :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
        standardSymplecticChainScheme R π m a) ≃
      {N : G(m, A ⊗[R] (Fin (m + m) → R); A) //
        N.toSubmodule ≤ ((toBilin' (JAntidiag m R)).baseChange A).orthogonal N.toSubmodule} :=
  pairingSchemeHomEquiv.trans <| Equiv.subtypeEquiv (Equiv.funUnique (Fin 1) _) fun N ↦ by
    -- the transition is multiplication by `π`, which preserves every submodule
    have htrans : (N 0).toSubmodule.map ((standardChainTransition R π a 0).baseChange A) ≤
        (N 0).toSubmodule := by
      rw [standardChainTransition_eq_smul_one, LinearMap.baseChange_smul, LinearMap.baseChange_one,
        ← algebraMap_smul A]
      exact (Submodule.map_smul_le_map _ _ _).trans (Submodule.map_id _).le
    -- every pairing condition pairs the unique summand with itself, and there is one
    simp only [Fin.forall_fin_one, Subtype.forall, Prod.forall, Equiv.funUnique_apply,
      Fin.default_eq_zero, finRotate_one, Equiv.refl_apply, id_eq, htrans, true_and]
    simp only [iff_true_intro ha, true_implies, le_iff_mem_imp_mem,
      LinearMap.BilinForm.mem_orthogonal_iff]
    exact ⟨fun h y hy x hx ↦ h x hx y hy, fun h x hx y hy ↦ h hy x hx⟩

/-- The Lagrangian point attached to an affine point of the one-lattice symplectic incidence scheme
is the unique summand of its family. -/
@[simp]
theorem coe_standardSymplecticChainSchemeHomEquivFinOne_apply {A : Type u} [CommRing A]
    [Algebra R A] {a : Fin 1 → Fin (m + m)} (ha : a 0 = -a 0)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardSymplecticChainScheme R π m a) :
    (standardSymplecticChainSchemeHomEquivFinOne ha g).val = (pairingSchemeHomEquiv g).val 0 :=
  (rfl)

/-- The family of the affine point attached to a Lagrangian point `N` has `N` as its unique
summand. -/
@[simp]
theorem pairingSchemeHomEquiv_standardSymplecticChainSchemeHomEquivFinOne_symm_apply
    {A : Type u} [CommRing A] [Algebra R A] {a : Fin 1 → Fin (m + m)} (ha : a 0 = -a 0)
    (N : {N : G(m, A ⊗[R] (Fin (m + m) → R); A) //
      N.toSubmodule ≤ ((toBilin' (JAntidiag m R)).baseChange A).orthogonal N.toSubmodule})
    (i : Fin 1) :
    (pairingSchemeHomEquiv
      ((standardSymplecticChainSchemeHomEquivFinOne (π := π) ha).symm N)).val i = N.val := by
  simp [standardSymplecticChainSchemeHomEquivFinOne]

end TauCeti.AlgebraicGeometry
