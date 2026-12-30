/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Pairing
public import TauCeti.AlgebraicGeometry.Grassmannian.Smooth
public import TauCeti.RingTheory.Grassmannian.Dual

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints
import TauCeti.CategoryTheory.Limits.MorphismProperty

/-!
# Families of quotients paired by an involution

Let `M` be a module over a commutative ring `R`, let `q j` be natural numbers for `j : Fin n`, let
`σ` be an involution of `Fin n`, and let `ψ j` be bilinear forms on `M`. This file studies the
scheme of families `N j` of submodules of `M` with projective quotients of ranks `q j` such that
`N j` and `N (σ j)` are orthogonal for `ψ j`, for every `j`. It is the pairing scheme
`TauCeti.AlgebraicGeometry.pairingScheme` without transitions.

If `σ j = j`, the condition says that `N j` is isotropic for `ψ j`. For the `j` with `σ j ≠ j`,
suppose that `ψ j` is a perfect pairing, that `M` has rank `q j + q (σ j)`, and that `ψ (σ j)` is a
multiple of the flip of `ψ j` (`TauCeti.AlgebraicGeometry.IsConjugatePairing`), and let `M` be
finite projective. Then, for these `j`, `N (σ j)` is the orthogonal of `N j`, and `N j` is
arbitrary. So the scheme is the product over `Spec R` of

* the isotropic Grassmannians of `ψ j`, for the fixed points `j` of `σ`;
* the Grassmannians of quotients of `M` of rank `q j`, for one `j` out of each pair `{j, σ j}`
  with `σ j ≠ j`.

This is the shape of the generic fibre of a local model of PEL type, where `σ` is the action of the
involution of the algebra on its simple factors over a splitting field; see
`TauCeti.AlgebraicGeometry.LocalModel.Naive.Polarized`.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsConjugatePairing`: the conditions on `q`, `σ` and `ψ`.
* `TauCeti.AlgebraicGeometry.conjugatePairingScheme`: the scheme of the families above.
* `TauCeti.AlgebraicGeometry.conjugatePairingSchemeHomEquiv`: its affine points are these families;
  `conjugatePairingSchemeHomEquiv_apply_of_comp` is the naturality.
* `TauCeti.AlgebraicGeometry.conjugatePairingFactor`,
  `TauCeti.AlgebraicGeometry.conjugatePairingProj`: the factors of the product and the projections
  to them.
* `TauCeti.AlgebraicGeometry.isLimitConjugatePairingFan`: these projections form a product, under
  `TauCeti.AlgebraicGeometry.IsConjugatePairing` and for `M` finite projective.

## Main results

* `TauCeti.AlgebraicGeometry.IsConjugatePairing.exists_forall_apply_eq_zero` and
  `TauCeti.AlgebraicGeometry.IsConjugatePairing.eq_of_forall_apply_eq_zero`: under
  `TauCeti.AlgebraicGeometry.IsConjugatePairing`, for `M` finite projective and `σ j ≠ j`, a point
  at `j` has exactly one orthogonal partner at `σ j`.
* `TauCeti.AlgebraicGeometry.conjugatePairingScheme_hom_ext`: a morphism over the base into the
  scheme is determined by its projections to the Grassmannians.
* `TauCeti.AlgebraicGeometry.smooth_conjugatePairingScheme_hom`: under
  `TauCeti.AlgebraicGeometry.IsConjugatePairing` and for `M` finite projective, the scheme is smooth
  over the base if the isotropic Grassmannians at the fixed points of `σ` are.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27, for the duality condition.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module Module.Grassmannian
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ}

/-- The conditions on quotient ranks `q`, an involution `σ` and bilinear forms `ψ` on `M` under
which, if `M` is finite projective and `σ j ≠ j`, the submodule at `σ j` is determined by the one at
`j` as its orthogonal for `ψ j`. Nothing is required of `ψ j` if `σ j = j`. -/
structure IsConjugatePairing (q : Fin n → ℕ) (σ : Fin n → Fin n)
    (ψ : Fin n → LinearMap.BilinForm R M) : Prop where
  /-- `σ` is an involution. -/
  involutive : Function.Involutive σ
  /-- The form at `σ j` is a multiple of the flip of the form at `j`. -/
  exists_eq_smul_flip {j : Fin n} (hj : σ j ≠ j) : ∃ c : R, ψ (σ j) = c • (ψ j).flip
  /-- The form at `j` is a perfect pairing. -/
  isPerfPair {j : Fin n} (hj : σ j ≠ j) : (ψ j).IsPerfPair
  /-- The quotient ranks at `j` and `σ j` add up to the rank of `M`. -/
  rankAtStalk_eq {j : Fin n} (hj : σ j ≠ j) (p : PrimeSpectrum R) :
    rankAtStalk (R := R) M p = q j + q (σ j)

namespace IsConjugatePairing

variable {q : Fin n → ℕ} {σ : Fin n → Fin n} {ψ : Fin n → LinearMap.BilinForm R M}
  {A : Type u} [CommRing A] [Algebra R A]

/-- For the trivial involution there is no condition on the forms. -/
protected theorem id (q : Fin n → ℕ) (ψ : Fin n → LinearMap.BilinForm R M) :
    IsConjugatePairing q id ψ where
  involutive _ := rfl
  exists_eq_smul_flip hj := (hj rfl).elim
  isPerfPair hj := (hj rfl).elim
  rankAtStalk_eq hj := (hj rfl).elim

/-- Under `IsConjugatePairing` and for `σ j ≠ j`, orthogonality for `ψ j` implies orthogonality for
`ψ (σ j)` in the other order. -/
theorem baseChange_apply_eq_zero (h : IsConjugatePairing q σ ψ) {j : Fin n} (hj : σ j ≠ j)
    {x y : A ⊗[R] M} (hxy : (ψ j).baseChange A x y = 0) : (ψ (σ j)).baseChange A y x = 0 := by
  obtain ⟨c, hc⟩ := h.exists_eq_smul_flip hj
  simp [hc, LinearMap.BilinForm.baseChange_flip, hxy]

variable [Module.Finite R M] [Module.Projective R M]

/-- **Uniqueness of the partner.** Under `IsConjugatePairing`, for `M` finite projective and
`σ j ≠ j`, at most one point at `σ j` is orthogonal to a given point at `j`. -/
theorem eq_of_forall_apply_eq_zero (h : IsConjugatePairing q σ ψ) {j : Fin n} (hj : σ j ≠ j)
    {N : G(q j, A ⊗[R] M; A)} {N₁ N₂ : G(q (σ j), A ⊗[R] M; A)}
    (h₁ : ∀ x ∈ N.toSubmodule, ∀ y ∈ N₁.toSubmodule, (ψ j).baseChange A x y = 0)
    (h₂ : ∀ x ∈ N.toSubmodule, ∀ y ∈ N₂.toSubmodule, (ψ j).baseChange A x y = 0) : N₁ = N₂ := by
  have := h.isPerfPair hj
  have hr (p) : rankAtStalk (R := A) (A ⊗[R] M) p = q j + q (σ j) :=
    (rankAtStalk_baseChange p).trans (h.rankAtStalk_eq hj _)
  exact ((eq_orthogonal_iff hr ((ψ j).baseChange A) N N₁).2 h₁).trans
    ((eq_orthogonal_iff hr ((ψ j).baseChange A) N N₂).2 h₂).symm

/-- **Existence of the partner.** Under `IsConjugatePairing`, for `M` finite projective and
`σ j ≠ j`, some point at `σ j` is orthogonal to a given point at `j`. -/
theorem exists_forall_apply_eq_zero (h : IsConjugatePairing q σ ψ) {j : Fin n} (hj : σ j ≠ j)
    (N : G(q j, A ⊗[R] M; A)) : ∃ N' : G(q (σ j), A ⊗[R] M; A),
      ∀ x ∈ N.toSubmodule, ∀ y ∈ N'.toSubmodule, (ψ j).baseChange A x y = 0 := by
  have := h.isPerfPair hj
  have hr (p) : rankAtStalk (R := A) (A ⊗[R] M) p = q j + q (σ j) :=
    (rankAtStalk_baseChange p).trans (h.rankAtStalk_eq hj _)
  exact ⟨N.orthogonal hr ((ψ j).baseChange A), (eq_orthogonal_iff hr _ N _).1 rfl⟩

end IsConjugatePairing

/-! ### The scheme of paired families -/

section Scheme

variable (q : Fin n → ℕ) (σ : Fin n → Fin n) (ψ : Fin n → LinearMap.BilinForm R M)
  (T : Set (Fin n)) {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

variable (R M) in
/-- The scheme of families of submodules `N j` of `M` with projective quotients of ranks `q j` such
that `N j` and `N (σ j)` are orthogonal for `ψ j`, for every `j`. -/
noncomputable def conjugatePairingScheme : Over (Spec (.of R)) :=
  pairingScheme R M q (Empty.elim : Empty → Fin n) Empty.elim Empty.elim id σ ψ

-- The API of `pairingScheme` is transferred by unfolding `conjugatePairingScheme` up to naturality
-- below, and in `conjugatePairingIsotropicProj` with its characterization. Nothing else unfolds it.

/-- The scheme of paired families of submodules of a finite module is proper over the base. -/
instance isProper_conjugatePairingScheme_hom [Module.Finite R M] :
    IsProper (conjugatePairingScheme R M q σ ψ).hom :=
  isProper_pairingScheme_hom ..

/-- The projection of `conjugatePairingScheme R M q σ ψ` to the `j`th Grassmannian. -/
noncomputable def conjugatePairingGrassmannianProj (j : Fin n) :
    conjugatePairingScheme R M q σ ψ ⟶ Over.mk (toSpec R M (q j)) :=
  Over.homMk (pairingSchemeπ R M q _ _ _ id σ ψ j) (pairingSchemeπ_toSpec ..)

variable {q σ ψ}

/-- A morphism over the base into `conjugatePairingScheme R M q σ ψ` is determined by its
projections to the Grassmannians. -/
theorem conjugatePairingScheme_hom_ext {X : Over (Spec (.of R))}
    {f g : X ⟶ conjugatePairingScheme R M q σ ψ}
    (h : ∀ j, f ≫ conjugatePairingGrassmannianProj q σ ψ j =
      g ≫ conjugatePairingGrassmannianProj q σ ψ j) : f = g :=
  Over.OverMorphism.ext <| pairingScheme_hom_ext ((Over.w f).trans (Over.w g).symm) fun j ↦
    congrArg Over.Hom.left (h j)

/-- **The universal property.** Affine points of `conjugatePairingScheme R M q σ ψ` are the families
of submodules of `A ⊗[R] M` with finite projective quotients of ranks `q j` such that the `j`th and
the `σ j`th submodules are orthogonal for the base change of `ψ j`, for every `j`. -/
noncomputable def conjugatePairingSchemeHomEquiv :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ conjugatePairingScheme R M q σ ψ) ≃
      {N : ∀ j, G(q j, A ⊗[R] M; A) // ∀ j, ∀ x ∈ (N j).toSubmodule,
        ∀ y ∈ (N (σ j)).toSubmodule, (ψ j).baseChange A x y = 0} :=
  pairingSchemeHomEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ and_iff_right isEmptyElim)

/-- The `j`th Grassmannian point of a paired family is classified by its `j`th projection. -/
@[simp]
theorem toSchemeHom_conjugatePairingSchemeHomEquiv_apply
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ conjugatePairingScheme R M q σ ψ)
    (j : Fin n) :
    toSchemeHom ((conjugatePairingSchemeHomEquiv g).val j) =
      g.left ≫ (conjugatePairingGrassmannianProj q σ ψ j).left :=
  toSchemeHom_pairingSchemeHomEquiv_apply g j

/-- The morphism associated to a paired family classifies each of its Grassmannian points under the
corresponding projection. -/
@[reassoc (attr := simp)]
theorem conjugatePairingSchemeHomEquiv_symm_apply_grassmannianProj
    (N : {N : ∀ j, G(q j, A ⊗[R] M; A) // ∀ j, ∀ x ∈ (N j).toSubmodule,
      ∀ y ∈ (N (σ j)).toSubmodule, (ψ j).baseChange A x y = 0}) (j : Fin n) :
    (conjugatePairingSchemeHomEquiv.symm N).left ≫ (conjugatePairingGrassmannianProj q σ ψ j).left =
      toSchemeHom (N.val j) := by
  rw [← toSchemeHom_conjugatePairingSchemeHomEquiv_apply, Equiv.apply_symm_apply]

/-- **Naturality.** Precomposition by an affine algebra map base changes each Grassmannian point of
a paired family. -/
theorem conjugatePairingSchemeHomEquiv_apply_of_comp (f : A →ₐ[R] B)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      conjugatePairingScheme R M q σ ψ)
    (g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
      conjugatePairingScheme R M q σ ψ)
    (h : Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ g.left = g'.left) (j : Fin n) :
    (conjugatePairingSchemeHomEquiv g').val j =
      map f ((conjugatePairingSchemeHomEquiv g).val j) :=
  pairingSchemeHomEquiv_apply_of_comp f g g' h j

/-! ### The factors -/

variable (q σ ψ)

/-- The factors of `conjugatePairingScheme R M q σ ψ`: the isotropic Grassmannian of `ψ j` for a
fixed point `j` of `σ`, and the Grassmannian of quotients of `M` of rank `q j` for `j ∈ T`. Here `T`
is meant to contain one element of each pair `{j, σ j}` with `σ j ≠ j`. -/
noncomputable abbrev conjugatePairingFactor : {j // σ j = j} ⊕ T → Over (Spec (.of R)) :=
  Sum.elim (fun j ↦ Over.mk ((schemeIsotropicLocus (q j) (ψ j)).subschemeι ≫ toSpec R M (q j)))
    fun j ↦ Over.mk (toSpec R M (q j))

variable {q σ ψ} in
/-- At a fixed point `j` of `σ`, the submodules of the points are isotropic for `ψ j`. -/
theorem conjugatePairingScheme_toSubmodule_le_orthogonal
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ conjugatePairingScheme R M q σ ψ)
    {j : Fin n} (hj : σ j = j) :
    ((conjugatePairingSchemeHomEquiv g).val j).toSubmodule ≤
      ((ψ j).baseChange A).orthogonal ((conjugatePairingSchemeHomEquiv g).val j).toSubmodule := by
  intro y hy
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine fun x hx ↦ (conjugatePairingSchemeHomEquiv g).property j x hx y ?_
  rwa [congrArg (fun i ↦ ((conjugatePairingSchemeHomEquiv g).val i).toSubmodule) hj]

/-- The projection of `conjugatePairingScheme R M q σ ψ` to the isotropic Grassmannian at a fixed
point `j` of `σ`. -/
noncomputable def conjugatePairingIsotropicProj (j : Fin n) (hj : σ j = j) :
    conjugatePairingScheme R M q σ ψ ⟶
      Over.mk ((schemeIsotropicLocus (q j) (ψ j)).subschemeι ≫ toSpec R M (q j)) :=
  pairingSchemeIsotropicProjection j (ψ j) fun _ _ _ g ↦
    conjugatePairingScheme_toSubmodule_le_orthogonal g hj

/-- The projections of `conjugatePairingScheme R M q σ ψ` to its factors. -/
noncomputable def conjugatePairingProj :
    ∀ i, conjugatePairingScheme R M q σ ψ ⟶ conjugatePairingFactor q σ ψ T i
  | .inl j => conjugatePairingIsotropicProj q σ ψ j j.property
  | .inr j => conjugatePairingGrassmannianProj q σ ψ j

variable {q σ ψ T}

@[simp]
theorem conjugatePairingProj_inl (j : {j // σ j = j}) :
    conjugatePairingProj q σ ψ T (.inl j) = conjugatePairingIsotropicProj q σ ψ j j.property :=
  (rfl)

@[simp]
theorem conjugatePairingProj_inr (j : T) :
    conjugatePairingProj q σ ψ T (.inr j) = conjugatePairingGrassmannianProj q σ ψ j :=
  (rfl)

@[reassoc (attr := simp)]
theorem conjugatePairingIsotropicProj_left_comp_subschemeι (j : Fin n) (hj : σ j = j) :
    (conjugatePairingIsotropicProj q σ ψ j hj).left ≫
        (schemeIsotropicLocus (q j) (ψ j)).subschemeι =
      (conjugatePairingGrassmannianProj q σ ψ j).left :=
  pairingSchemeIsotropicProjection_left_comp_subschemeι ..

variable [Module.Finite R M] [Module.Projective R M]

private theorem injective_comp_conjugatePairingProj (h : IsConjugatePairing q σ ψ)
    (hT : ∀ j, j ∈ T ↔ σ j ≠ j ∧ σ j ∉ T) :
    Function.Injective fun (a : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      conjugatePairingScheme R M q σ ψ) i ↦ a ≫ conjugatePairingProj q σ ψ T i := by
  intro a a' haa'
  have hmem (j) (hj : j ∈ T) :
      (conjugatePairingSchemeHomEquiv a).val j = (conjugatePairingSchemeHomEquiv a').val j := by
    have hπ : a ≫ conjugatePairingGrassmannianProj q σ ψ j =
        a' ≫ conjugatePairingGrassmannianProj q σ ψ j := congrFun haa' (.inr ⟨j, hj⟩)
    exact toSchemeHom_injective (by simpa using congrArg Over.Hom.left hπ)
  refine conjugatePairingSchemeHomEquiv.injective (Subtype.ext (funext fun j ↦ ?_))
  by_cases hj : σ j = j
  · have hπ : a ≫ conjugatePairingIsotropicProj q σ ψ j hj =
        a' ≫ conjugatePairingIsotropicProj q σ ψ j hj := congrFun haa' (.inl ⟨j, hj⟩)
    refine toSchemeHom_injective ?_
    simpa using congrArg Over.Hom.left hπ =≫ (schemeIsotropicLocus (q j) (ψ j)).subschemeι
  by_cases hjT : j ∈ T
  · exact hmem j hjT
  -- otherwise `σ j ∈ T`, and the `j`th point is the orthogonal of the `σ j`th
  have hσ : σ j ∈ T := by_contra fun hσ ↦ hjT ((hT j).2 ⟨hj, hσ⟩)
  have key := h.eq_of_forall_apply_eq_zero (h.involutive.injective.ne hj)
    ((conjugatePairingSchemeHomEquiv a).property (σ j))
    (hmem _ hσ ▸ (conjugatePairingSchemeHomEquiv a').property (σ j))
  rwa [h.involutive j] at key

/-- Points of the Grassmannians at the fixed points of `σ`, isotropic for `ψ`, and at the elements
of `T` extend to a family that satisfies all the orthogonality conditions. -/
private theorem exists_extend (h : IsConjugatePairing q σ ψ)
    (hT : ∀ j, j ∈ T ↔ σ j ≠ j ∧ σ j ∉ T)
    (P : ∀ j : {j // σ j = j}, G(q j, A ⊗[R] M; A)) (Q : ∀ j : T, G(q j, A ⊗[R] M; A))
    (hP : ∀ j, (P j).toSubmodule ≤ ((ψ j).baseChange A).orthogonal (P j).toSubmodule) :
    ∃ N : ∀ j, G(q j, A ⊗[R] M; A), (∀ j : {j // σ j = j}, N j = P j) ∧ (∀ j : T, N j = Q j) ∧
      ∀ j, ∀ x ∈ (N j).toSubmodule, ∀ y ∈ (N (σ j)).toSubmodule,
        (ψ j).baseChange A x y = 0 := by
  have hex (j) : ∃ N : G(q j, A ⊗[R] M; A), (∀ hj : σ j = j, N = P ⟨j, hj⟩) ∧
      (∀ hj : j ∈ T, N = Q ⟨j, hj⟩) ∧ ∀ i : T, σ i = j →
        ∀ x ∈ (Q i).toSubmodule, ∀ y ∈ N.toSubmodule, (ψ i).baseChange A x y = 0 := by
    by_cases hj : σ j = j
    · refine ⟨P ⟨j, hj⟩, fun _ ↦ rfl, fun hjT ↦ (((hT j).1 hjT).1 hj).elim, fun i hi ↦ ?_⟩
      exact (((hT i).1 i.property).1 (h.involutive.injective (hi ▸ hj))).elim
    by_cases hjT : j ∈ T
    · exact ⟨Q ⟨j, hjT⟩, fun hj' ↦ (hj hj').elim, fun _ ↦ rfl,
        fun i hi ↦ (((hT i).1 i.property).2 (hi ▸ hjT)).elim⟩
    obtain ⟨i, rfl⟩ := h.involutive.surjective j
    have hi : i ∈ T := (hT i).2 ⟨fun hi ↦ hj (congrArg σ hi), hjT⟩
    obtain ⟨N, hN⟩ := h.exists_forall_apply_eq_zero ((hT i).1 hi).1 (Q ⟨i, hi⟩)
    refine ⟨N, fun hj' ↦ (hj hj').elim, fun hj' ↦ (hjT hj').elim, fun i' hi' ↦ ?_⟩
    obtain rfl : i' = ⟨i, hi⟩ := Subtype.ext (h.involutive.injective hi')
    exact hN
  choose N hNP hNQ hN using hex
  refine ⟨N, fun j ↦ hNP j j.property, fun j ↦ hNQ j j.property, fun j ↦ ?_⟩
  by_cases hj : σ j = j
  · intro x hx y hy
    rw [congrArg (fun i ↦ (N i).toSubmodule) hj, hNP j hj] at hy
    rw [hNP j hj] at hx
    exact LinearMap.BilinForm.mem_orthogonal_iff.1 (hP ⟨j, hj⟩ hy) x hx
  by_cases hjT : j ∈ T
  · rw [hNQ j hjT]
    exact hN (σ j) ⟨j, hjT⟩ rfl
  have hσ : σ j ∈ T := by_contra fun hσ ↦ hjT ((hT j).2 ⟨hj, hσ⟩)
  intro x hx y hy
  rw [hNQ _ hσ] at hy
  have key := h.baseChange_apply_eq_zero (h.involutive.injective.ne hj)
    (hN j ⟨σ j, hσ⟩ (h.involutive j) y hy x hx)
  rwa [h.involutive j] at key

private theorem surjective_comp_conjugatePairingProj (h : IsConjugatePairing q σ ψ)
    (hT : ∀ j, j ∈ T ↔ σ j ≠ j ∧ σ j ∉ T) :
    Function.Surjective fun (a : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      conjugatePairingScheme R M q σ ψ) i ↦ a ≫ conjugatePairingProj q σ ψ T i := by
  intro y
  let P (j : {j // σ j = j}) := (schemeIsotropicLocusHomEquiv (q j) (ψ j) A).symm
    ⟨(y (.inl j)).left, Over.w (y (.inl j))⟩
  let Q (j : T) := (schemeHomEquiv (R := R) (M := M) (k := q j) (A := A)).symm
    ⟨(y (.inr j)).left, Over.w (y (.inr j))⟩
  obtain ⟨N, hNP, hNQ, hN⟩ := exists_extend h hT (fun j ↦ (P j).val) Q fun j ↦ (P j).property
  let a : _ ⟶ conjugatePairingScheme R M q σ ψ :=
    conjugatePairingSchemeHomEquiv.symm ⟨N, hN⟩
  have hl (j : {j // σ j = j}) :
      a ≫ conjugatePairingIsotropicProj q σ ψ j j.property = y (.inl j) := by
    refine Over.OverMorphism.ext ((cancel_mono (schemeIsotropicLocus (q j) (ψ j)).subschemeι).1 ?_)
    simp [a, hNP, P]
  have hr (j : T) : a ≫ conjugatePairingGrassmannianProj q σ ψ j = y (.inr j) :=
    Over.OverMorphism.ext (by simp [a, hNQ, Q])
  exact ⟨a, funext (Sum.rec hl hr)⟩

/-- **The scheme of families paired by an involution is a product** over the base, if `M` is finite
projective and, at the `j` with `σ j ≠ j`, the forms are perfect and the ranks complementary
(`IsConjugatePairing`). The factors are the isotropic Grassmannians at the fixed points of `σ`, and
one ordinary Grassmannian for each pair `{j, σ j}` with `σ j ≠ j`. The set `T` chooses an element of
each of these pairs; for example it can be `{j | j < σ j}`. -/
noncomputable def isLimitConjugatePairingFan (h : IsConjugatePairing q σ ψ)
    (hT : ∀ j, j ∈ T ↔ σ j ≠ j ∧ σ j ∉ T) :
    IsLimit (Fan.mk (conjugatePairingScheme R M q σ ψ) (conjugatePairingProj q σ ψ T)) :=
  Fan.isLimitOfAffinePoints _ fun A x ↦ by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective x
    algebraize [φ.hom]
    exact ⟨injective_comp_conjugatePairingProj h hT, surjective_comp_conjugatePairingProj h hT⟩

/-- **Smoothness.** Let `M` be finite projective and suppose that, at the `j` with `σ j ≠ j`, the
forms are perfect and the ranks complementary (`IsConjugatePairing`). The scheme of families paired
by `σ` is smooth over the base if the isotropic Grassmannians at the fixed points of `σ` are. -/
theorem smooth_conjugatePairingScheme_hom (h : IsConjugatePairing q σ ψ)
    (hψ : ∀ j, σ j = j →
      Smooth ((schemeIsotropicLocus (q j) (ψ j)).subschemeι ≫ toSpec R M (q j))) :
    Smooth (conjugatePairingScheme R M q σ ψ).hom := by
  have := Over.isClosedUnderFiniteProducts @Smooth (X := Spec (.of R))
  refine (MorphismProperty.overObj @Smooth).prop_of_isLimit_fan
    (isLimitConjugatePairingFan (T := {j | j < σ j}) h fun j ↦ ?_) ?_
  · simp only [Set.mem_ofPred_eq, h.involutive j]
    grind
  · rintro (j | j)
    · exact hψ j j.property
    · exact inferInstanceAs (Smooth (toSpec R M (q j)))

end Scheme

end TauCeti.AlgebraicGeometry
