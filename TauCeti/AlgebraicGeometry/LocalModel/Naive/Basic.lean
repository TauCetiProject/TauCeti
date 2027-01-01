/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Projective
public import TauCeti.RingTheory.Grassmannian.DeterminantLocus

/-!
# Naive local models

Rapoport and Zink attach to an integral EL or PEL datum a projective scheme over the ring of
integers of the reflex field, the *naive local model*. Let `O` be the order acting on a periodic
lattice chain `(Λ)`. Over a base `S` the naive local model classifies compatible families of
`O ⊗ 𝒪_S`-linear quotients `Λ ⊗ 𝒪_S ↠ t_Λ`, finite locally free over `𝒪_S`, such that

* the quotients are compatible with the inclusions of the chain and with its periodicity;
* `t_Λ` satisfies the *determinant condition*: the polynomial `det(b | t_Λ)`, `b ∈ O`, is the
  one of the weight space `V_1` of the minuscule cocharacter;
* in the polarized case the composite `t_Λ^∨ → (Λ ⊗ 𝒪_S)^∨ ≅ Λ^∨ ⊗ 𝒪_S → t_{Λ^∨}` vanishes.

Flatness over the base is *not* one of the conditions, and in general it fails
(`TauCeti.AlgebraicGeometry.not_flat_ramifiedQuadraticDatum`).

This file constructs this scheme over an arbitrary commutative ring `R` from the explicit data
`TauCeti.AlgebraicGeometry.NaiveModelDatum`, which one obtains from an EL or PEL datum by choosing
bases. By periodicity the family is determined by the quotients of the finitely many lattices of a
determining segment of the chain, and bases of these lattices identify all of them with one module
`M`. The inclusions of the segment and its periodicity isomorphisms become endomorphisms `trans a`
of `M`, the action on the `i`th lattice of a finite family of generators of the `ℤ_p`-module `O`
becomes a family `act i k` of endomorphisms, and the pairings of the lattices with their duals
become bilinear forms `form b`. An EL datum is the case without forms; the data of a periodic
system of modules for an EL datum, and the points in terms of its modules, are in
`TauCeti.AlgebraicGeometry.LocalModel.Naive.PeriodicSystem`. For the comparison of the generic
fibre with a product of Grassmannians see
`TauCeti.AlgebraicGeometry.LocalModel.Naive.GenericFiber`, and
`TauCeti.AlgebraicGeometry.LocalModel.Naive.Polarized` for data with forms.

The quotients are represented by their kernels `N i`, points of the Grassmannian of `M`. All
conditions except the determinant condition cut out a pairing scheme
(`TauCeti.AlgebraicGeometry.pairingScheme`) whose transitions are the endomorphisms `trans a` and,
from the `i`th step to itself, the endomorphisms `act i k`. On it the action descends to the
quotients, and the determinant condition is the closed condition given by the ideals
`Module.Grassmannian.determinantLocus`. It is imposed as an identity of polynomials, as in
Kottwitz's formulation, so it is meaningful over nonreduced bases and over finite fields.

## Main definitions

* `TauCeti.AlgebraicGeometry.NaiveModelDatum`: the data in coordinates.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.IsPoint`: the conditions on a family of Grassmannian
  points.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.scheme`: the naive local model.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.schemeι`: its closed immersion into the pairing scheme
  forgetting the determinant condition.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.schemeπ`: its projections to the Grassmannians.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.isoOfPoints`: the isomorphism of a scheme with the
  naive local model given by a natural bijection on affine points.

## Main results

* `TauCeti.AlgebraicGeometry.NaiveModelDatum.homEquiv`: the affine points of the naive local model
  are the families satisfying `IsPoint`; `homEquiv_apply_of_comp` is the naturality.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.hom_ext`: a morphism into the naive local model is
  determined by its structure map to the base and its projections to the Grassmannians.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.isIso_scheme_hom_of_existsUnique`: it is the base if
  exactly one family satisfies the conditions over every algebra.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.isProjectiveOver_scheme`: it is projective over the
  base when `⋀[R]^D.rank M` is a finite module, for instance when `M` is one.
* `TauCeti.AlgebraicGeometry.NaiveModelDatum.isPoint_iff_of_act_eq_smul_one`: when `O` acts by
  scalars with the expected polynomial, the action and the determinant condition impose nothing.

## References

* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), Definition 3.27.
* P. Scholze, J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics Studies
  207 (2020), Definition 21.6.8.
* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), §5, for the determinant condition.
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module.Grassmannian MvPolynomial
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

/-- The data defining a naive local model over `R`, in coordinates: `M` is the common module of the
`n` lattices of a determining segment of a periodic lattice chain, `κ` indexes a finite generating
family of the order acting on the chain, `τ` the inclusions and periodicity isomorphisms of the
segment, and `β` the duality conditions.

The commutation of the action with the transitions, which holds for the data coming from a lattice
chain, plays no role in the construction and is not required. -/
structure NaiveModelDatum (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (κ τ β : Type*) where
  /-- The rank of the quotients, the dimension of the weight space `V_1`. -/
  rank : ℕ
  /-- The step at which a transition starts. -/
  src : τ → Fin n
  /-- The step at which a transition ends. -/
  tgt : τ → Fin n
  /-- The inclusions and the periodicity isomorphisms of the lattice chain. -/
  trans : τ → Module.End R M
  /-- The action of the generators of the order on each lattice of the segment. -/
  act : Fin n → κ → Module.End R M
  /-- The first lattice of a duality condition. -/
  left : β → Fin n
  /-- The second lattice of a duality condition. -/
  right : β → Fin n
  /-- The pairing of the two lattices of a duality condition. -/
  form : β → LinearMap.BilinForm R M
  /-- The prescribed determinant polynomial of the action on the quotients. -/
  detPoly : MvPolynomial κ R

namespace NaiveModelDatum

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} {κ τ β : Type*}
  [Fintype κ] (D : NaiveModelDatum R M n κ τ β)
  {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- **The naive local model conditions** on a family of submodules `N i` of `A ⊗[R] M` with finite
projective quotients of rank `D.rank`. -/
structure IsPoint (N : Fin n → G(D.rank, A ⊗[R] M; A)) : Prop where
  /-- The quotients are compatible with the inclusions and the periodicity of the chain. -/
  map_trans_le (a : τ) :
    (N (D.src a)).toSubmodule.map ((D.trans a).baseChange A) ≤ (N (D.tgt a)).toSubmodule
  /-- The quotients are linear over the order. -/
  mem_invtSubmodule (i : Fin n) (k : κ) :
    (N i).toSubmodule ∈ Module.End.invtSubmodule ((D.act i k).baseChange A)
  /-- The kernels attached to a lattice and to its dual are orthogonal. If the forms are perfect
  and `M` has rank `2 * D.rank`, this says that the orthogonal of the first is contained in the
  second (`Module.Grassmannian.toSubmodule_orthogonal_le_iff`), that is, that
  `t_Λ^∨ → (Λ ⊗ A)^∨ ≅ Λ^∨ ⊗ A → t_{Λ^∨}` vanishes. -/
  form_eq_zero (b : β) : ∀ x ∈ (N (D.left b)).toSubmodule, ∀ y ∈ (N (D.right b)).toSubmodule,
    (D.form b).baseChange A x y = 0
  /-- The determinant condition, as an identity of polynomials. -/
  quotientDetPoly_eq (i : Fin n) : quotientDetPoly (N i) (D.act i) (mem_invtSubmodule i) =
    MvPolynomial.map (algebraMap R A) D.detPoly

/-- The scheme of the compatible families of quotients linear over the order and satisfying the
duality conditions, without the determinant condition: the pairing scheme whose transitions are
those of the chain and the endomorphisms `D.act i k` of its steps. -/
noncomputable abbrev equivariantScheme : Over (Spec (.of R)) :=
  pairingScheme R M (fun _ ↦ D.rank) (Sum.elim D.src Prod.fst) (Sum.elim D.tgt Prod.fst)
    (Sum.elim D.trans fun p : Fin n × κ ↦ D.act p.1 p.2) D.left D.right D.form

omit [Fintype κ] in
/-- The submodules of an affine point of the equivariant scheme are stable under the action. -/
theorem mem_invtSubmodule_pairingSchemeHomEquiv
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ D.equivariantScheme)
    (i : Fin n) (k : κ) :
    ((pairingSchemeHomEquiv g).val i).toSubmodule ∈
      Module.End.invtSubmodule ((D.act i k).baseChange A) :=
  (Module.End.mem_invtSubmodule_iff_map_le _).2
    ((pairingSchemeHomEquiv g).property.1 (Sum.inr (i, k)))

/-- The ideal of an affine point of the equivariant scheme: the sum over the steps of the
determinant loci. -/
private noncomputable def pointIdeal
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ D.equivariantScheme) : Ideal A :=
  ⨆ i, determinantLocus ((pairingSchemeHomEquiv g).val i) (D.act i)
    (D.mem_invtSubmodule_pairingSchemeHomEquiv g i) D.detPoly

private theorem pointIdeal_eq_bot_iff
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ D.equivariantScheme) :
    D.pointIdeal g = ⊥ ↔ D.IsPoint (pairingSchemeHomEquiv g).val := by
  simp only [pointIdeal, iSup_eq_bot, determinantLocus_eq_bot_iff]
  exact ⟨fun h ↦ ⟨fun a ↦ (pairingSchemeHomEquiv g).property.1 (Sum.inl a),
    D.mem_invtSubmodule_pairingSchemeHomEquiv g, (pairingSchemeHomEquiv g).property.2, h⟩,
    fun h ↦ h.quotientDetPoly_eq⟩

private theorem pointIdeal_map (f : A →ₐ[R] B)
    {g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ D.equivariantScheme}
    {g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶ D.equivariantScheme}
    (h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ g.left = g'.left) :
    D.pointIdeal g' = Ideal.map f (D.pointIdeal g) := by
  rw [AlgHom.toRingHom_eq_coe] at h
  simp only [pointIdeal, Ideal.map_iSup]
  refine iSup_congr fun i ↦ ?_
  rw [← determinantLocus_map]
  congr 1
  exact pairingSchemeHomEquiv_apply_of_comp f g g' h i

/-- The ideal sheaf of the determinant condition on the equivariant scheme: over an affine point it
is generated by the determinant loci of all the steps. -/
noncomputable def determinantIncidence : D.equivariantScheme.left.IdealSheafData :=
  D.equivariantScheme.hom.idealSheafOfAffinePoints
    (fun g ↦ D.pointIdeal (Over.homMk g.val g.property)) (fun f _ _ h ↦ D.pointIdeal_map f h)

/-- **The naive local model** of the datum `D`: the scheme over `R` of the compatible families of
quotients of rank `D.rank`, linear over the order, that satisfy the duality conditions and the
determinant condition. It need not be flat over `R`. -/
noncomputable def scheme : Over (Spec (.of R)) :=
  Over.mk (D.determinantIncidence.subschemeι ≫ D.equivariantScheme.hom)

/-- The closed immersion of the naive local model into the equivariant scheme, forgetting the
determinant condition. -/
noncomputable def schemeι : D.scheme ⟶ D.equivariantScheme :=
  Over.homMk D.determinantIncidence.subschemeι rfl

/-- The ideal of the closed immersion `D.schemeι` is the determinant incidence. -/
theorem ker_schemeι : D.schemeι.left.ker = D.determinantIncidence :=
  Scheme.IdealSheafData.ker_subschemeι _

/-- Forgetting the determinant condition is a closed immersion. -/
instance : IsClosedImmersion D.schemeι.left :=
  inferInstanceAs (IsClosedImmersion D.determinantIncidence.subschemeι)

/-- **The naive local model is projective** over the base when the exterior power of `M` of degree
the rank of the quotients is finite, for instance when `M` is a finite module. -/
instance isProjectiveOver_scheme [Module.Finite R (⋀[R]^D.rank M)] :
    D.scheme.left.IsProjectiveOver R :=
  Scheme.IsProjectiveOver.of_isClosedImmersion R D.schemeι.left

/-- The naive local model is proper over the base when the exterior power of `M` of degree the rank
of the quotients is finite, for instance when `M` is a finite module. -/
instance isProper_scheme_hom [Module.Finite R (⋀[R]^D.rank M)] : IsProper D.scheme.hom :=
  inferInstanceAs (IsProper (D.scheme.left ↘ Spec (.of R)))

/-- The projection of the naive local model to the Grassmannian of its `i`th step. -/
noncomputable def schemeπ (i : Fin n) : D.scheme.left ⟶ Module.Grassmannian.scheme R M D.rank :=
  D.schemeι.left ≫ pairingSchemeπ R M (fun _ ↦ D.rank) _ _ _ D.left D.right D.form i

@[reassoc (attr := simp)]
theorem schemeι_comp_pairingSchemeπ (i : Fin n) :
    D.schemeι.left ≫ pairingSchemeπ R M (fun _ ↦ D.rank) _ _ _ D.left D.right D.form i =
      D.schemeπ i :=
  (rfl)

@[reassoc (attr := simp)]
theorem schemeπ_toSpec (i : Fin n) :
    D.schemeπ i ≫ Module.Grassmannian.toSpec R M D.rank = D.scheme.hom := by
  rw [schemeπ, Category.assoc, pairingSchemeπ_toSpec, Over.w]

variable {D}

/-- The pullback of the determinant incidence to an affine point of the equivariant scheme is the
sum of the determinant loci of its steps. -/
theorem comap_determinantIncidence
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ D.equivariantScheme) :
    D.determinantIncidence.comap g.left = Scheme.IdealSheafData.ofIdealTop
      ((⨆ i, determinantLocus ((pairingSchemeHomEquiv g).val i) (D.act i)
        (D.mem_invtSubmodule_pairingSchemeHomEquiv g i) D.detPoly).map
        (Scheme.ΓSpecIso (.of A)).inv.hom) :=
  Scheme.Hom.comap_idealSheafOfAffinePoints D.equivariantScheme.hom
    (fun p ↦ D.pointIdeal (Over.homMk p.val p.property))
    (fun f _ _ h ↦ D.pointIdeal_map f h) ⟨g.left, Over.w g⟩

/-- A morphism into the naive local model is determined by its structure map to the base and its
projections to the Grassmannians. -/
theorem hom_ext {T : Scheme} {f g : T ⟶ D.scheme.left}
    (hbase : f ≫ D.scheme.hom = g ≫ D.scheme.hom)
    (hπ : ∀ i, f ≫ D.schemeπ i = g ≫ D.schemeπ i) : f = g := by
  apply (cancel_mono D.schemeι.left).1
  refine pairingScheme_hom_ext ?_ fun i ↦ ?_
  · simpa only [Category.assoc, Over.w] using hbase
  · simpa only [Category.assoc, schemeι_comp_pairingSchemeπ] using hπ i

/-- **The universal property of the naive local model.** Its points with values in an `R`-algebra
`A` are the families of submodules of `A ⊗[R] M` with finite projective quotients of rank `D.rank`
satisfying the conditions `NaiveModelDatum.IsPoint`: compatibility with the chain, linearity over
the order, duality, and the determinant condition. -/
noncomputable def homEquiv :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ D.scheme) ≃
      {N : Fin n → G(D.rank, A ⊗[R] M; A) // D.IsPoint N} :=
  (Over.idealSheafOfAffinePointsSubschemeHomEquiv D.equivariantScheme
      (fun g ↦ D.pointIdeal g) (fun f _ _ h ↦ D.pointIdeal_map f h)).trans <|
    (pairingSchemeHomEquiv.subtypeEquiv D.pointIdeal_eq_bot_iff).trans <|
      Equiv.subtypeSubtypeEquivSubtype fun {_} hN ↦ ⟨Sum.rec hN.map_trans_le fun p ↦
        (Module.End.mem_invtSubmodule_iff_map_le _).1 (hN.mem_invtSubmodule p.1 p.2),
        hN.form_eq_zero⟩

/-- **Forgetting the determinant condition keeps the family of points.** -/
@[simp]
theorem pairingSchemeHomEquiv_comp_schemeι
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ D.scheme) :
    (pairingSchemeHomEquiv (g ≫ D.schemeι)).val = (homEquiv g).val :=
  congrArg (fun h ↦ (pairingSchemeHomEquiv h).val)
    (Over.coe_idealSheafOfAffinePointsSubschemeHomEquiv_apply D.equivariantScheme
      (fun g ↦ D.pointIdeal g) (fun f _ _ h ↦ D.pointIdeal_map f h) g).symm

/-- The `i`th Grassmannian point of an affine point of the naive local model is classified by its
`i`th projection. -/
@[simp]
theorem toSchemeHom_homEquiv_apply
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ D.scheme) (i : Fin n) :
    toSchemeHom ((homEquiv g).val i) = g.left ≫ D.schemeπ i := by
  rw [← pairingSchemeHomEquiv_comp_schemeι, toSchemeHom_pairingSchemeHomEquiv_apply, Over.comp_left,
    Category.assoc, schemeι_comp_pairingSchemeπ]

/-- The morphism to the naive local model associated to a family classifies each of its
Grassmannian points under the corresponding projection. -/
@[reassoc (attr := simp)]
theorem homEquiv_symm_apply_schemeπ (N : {N : Fin n → G(D.rank, A ⊗[R] M; A) // D.IsPoint N})
    (i : Fin n) : (homEquiv.symm N).left ≫ D.schemeπ i = toSchemeHom (N.val i) := by
  rw [← toSchemeHom_homEquiv_apply, Equiv.apply_symm_apply]

/-- **Naturality.** Precomposition by an affine algebra map base changes each Grassmannian point of
an affine point of the naive local model. -/
theorem homEquiv_apply_of_comp (f : A →ₐ[R] B)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ D.scheme)
    (g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶ D.scheme)
    (h : Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ g.left = g'.left) (i : Fin n) :
    (homEquiv g').val i = map f ((homEquiv g).val i) := by
  apply toSchemeHom_injective
  rw [toSchemeHom_homEquiv_apply, toSchemeHom_map, toSchemeHom_homEquiv_apply, ← Category.assoc, h]

/-- The naive local model conditions are stable under base change. -/
theorem IsPoint.map {N : Fin n → G(D.rank, A ⊗[R] M; A)} (hN : D.IsPoint N) (f : A →ₐ[R] B) :
    D.IsPoint fun i ↦ Module.Grassmannian.map f (N i) := by
  have h := (homEquiv (Over.homMk (Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫
    (homEquiv.symm ⟨N, hN⟩).left) (by
      rw [Category.assoc, Over.w]
      simp [← Spec.map_comp, ← CommRingCat.ofHom_comp]))).property
  convert h using 2 with i
  rw [homEquiv_apply_of_comp f (homEquiv.symm ⟨N, hN⟩) _ rfl, Equiv.apply_symm_apply]

/-! ### Recognizing the naive local model on affine points -/

section IsoOfPoints

variable {X : Over (Spec (.of R))}
  (E : ∀ (A : Type u) [CommRing A] [Algebra R A],
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ X) ≃
      {N : Fin n → G(D.rank, A ⊗[R] M; A) // D.IsPoint N})
  (hE : ∀ (A B : Type u) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ X)
    (g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶ X),
    Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ g.left = g'.left →
      ∀ i, (E B g').val i = Module.Grassmannian.map f ((E A g).val i))

/-- The morphism to the naive local model given on affine points by the maps `E A`. -/
private noncomputable def homOfPoints : X ⟶ D.scheme :=
  Over.homMk (Scheme.homOfAffinePointsOver X.hom
    (fun A _ _ g hg ↦ (homEquiv.symm (E A (Over.homMk g hg))).left)
    fun A B _ _ _ _ f g hg hg' ↦ by
      refine hom_ext ?_ fun i ↦ ?_
      · simp only [Category.assoc, Over.w, Over.mk_hom]
        exact (Spec.map_algHom_comp_map_algebraMap f).symm
      · rw [Category.assoc, homEquiv_symm_apply_schemeπ, homEquiv_symm_apply_schemeπ,
          ← toSchemeHom_map, hE A B f (Over.homMk g hg) (Over.homMk _ hg') rfl]) <|
    Scheme.hom_ext_of_forall_spec_over X.hom fun A _ _ g hg ↦ by
      rw [Scheme.comp_homOfAffinePointsOver_assoc _ _ _ _ hg, hg, Over.w]
      simp only [Over.mk_hom]

private theorem comp_homOfPoints
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ X) :
    g ≫ homOfPoints E hE = homEquiv.symm (E A g) :=
  Over.OverMorphism.ext <| (Scheme.comp_homOfAffinePointsOver _ _ _ _ (Over.w g)).trans <| by
    rw [Over.homMk_eta]

/-- **A scheme with the points of the naive local model is the naive local model.** Bijections, for
all `R`-algebras `A`, between the `A`-points of a scheme `X` over `R` and the families satisfying
the naive local model conditions, which are natural in `A`, come from an isomorphism of `X` with the
naive local model (`homEquiv_comp_isoOfPoints_hom`). -/
noncomputable def isoOfPoints : X ≅ D.scheme :=
  have : IsIso (homOfPoints E hE) := Scheme.isIso_of_forall_spec_over_bijective _ fun A _ _ ↦ by
    simpa only [comp_homOfPoints, Function.comp_def] using
      homEquiv.symm.bijective.comp (E A).bijective
  asIso (homOfPoints E hE)

/-- The isomorphism `isoOfPoints E hE` is given on affine points by `E`. -/
@[simp]
theorem homEquiv_comp_isoOfPoints_hom
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ X) :
    homEquiv (g ≫ (isoOfPoints E hE).hom) = E A g := by
  rw [isoOfPoints, asIso_hom, comp_homOfPoints, Equiv.apply_symm_apply]

/-- The inverse of the isomorphism `isoOfPoints E hE` is given on affine points by the inverse
of `E`. -/
@[simp]
theorem comp_isoOfPoints_inv
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ D.scheme) :
    g ≫ (isoOfPoints E hE).inv = (E A).symm (homEquiv g) := by
  rw [Equiv.eq_symm_apply, ← homEquiv_comp_isoOfPoints_hom E hE, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

end IsoOfPoints

variable (D) in
/-- If over every `R`-algebra exactly one family satisfies the naive local model conditions, then
the naive local model is the base. -/
theorem isIso_scheme_hom_of_existsUnique (h : ∀ (A : Type u) [CommRing A] [Algebra R A],
    ∃! N : Fin n → G(D.rank, A ⊗[R] M; A), D.IsPoint N) : IsIso D.scheme.hom := by
  have : IsIso (Over.mkIdTerminal.from D.scheme) :=
    Scheme.isIso_of_forall_spec_over_bijective _ fun A _ _ ↦ by
      have ⟨N, hN, hu⟩ := h A
      exact ⟨fun g g' _ ↦ homEquiv.injective <| Subtype.ext <|
        (hu _ (homEquiv g).property).trans (hu _ (homEquiv g').property).symm,
        fun _ ↦ ⟨homEquiv.symm ⟨N, hN⟩, Over.mkIdTerminal.hom_ext _ _⟩⟩
  have : IsIso (Over.mk (𝟙 (Spec (.of R)))).hom := inferInstanceAs (IsIso (𝟙 _))
  rw [← Over.w (Over.mkIdTerminal.from D.scheme)]
  infer_instance

/-- **Scalar actions.** If the order acts on every step through scalars `c k` and the prescribed
polynomial is `(∑ k, c k X k) ^ d`, with `d` the rank of the quotients, then the linearity over the
order and the determinant condition are automatic, and the naive local model conditions are the
compatibility with the chain and the duality. -/
theorem isPoint_iff_of_act_eq_smul_one (c : κ → R) (hact : ∀ i k, D.act i k = c k • 1)
    (hP : D.detPoly = (∑ k, C (c k) * X k) ^ D.rank) (N : Fin n → G(D.rank, A ⊗[R] M; A)) :
    D.IsPoint N ↔
      (∀ a, (N (D.src a)).toSubmodule.map ((D.trans a).baseChange A) ≤
        (N (D.tgt a)).toSubmodule) ∧
      ∀ b, ∀ x ∈ (N (D.left b)).toSubmodule, ∀ y ∈ (N (D.right b)).toSubmodule,
        (D.form b).baseChange A x y = 0 := by
  refine ⟨fun h ↦ ⟨h.map_trans_le, h.form_eq_zero⟩, fun h ↦ ?_⟩
  have hact' (i : Fin n) : D.act i = fun k ↦ c k • 1 := funext (hact i)
  refine ⟨h.1, fun i k ↦ ?_, h.2, fun i ↦ ?_⟩
  · rw [hact, Module.End.mem_invtSubmodule]
    intro x hx
    simpa using (N i).toSubmodule.smul_of_tower_mem (c k) hx
  · simp only [hact', hP, quotientDetPoly_smul_one]

end NaiveModelDatum

end TauCeti.AlgebraicGeometry
