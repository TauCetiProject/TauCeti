/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.Drinfeld.Regular
public import TauCeti.AlgebraicGeometry.LocalModel.Eisenstein.Grassmannian
public import TauCeti.AlgebraicGeometry.LocalModel.Naive.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Invariant

import TauCeti.RingTheory.Grassmannian.Range

/-!
# The Eisenstein model

Let `R` be a commutative ring, `O` an `R`-algebra with a map `O → R` such that `R → O → R` is the
identity, and `(u, v)` an Eisenstein pair (`TauCeti.IsEisensteinPair`). Let `D` be an `O`-algebra
with a presentation `Π c = σ(c) Π`, `Π ^ n = π`, `D = O' ⊕ O' Π ⊕ ⋯ ⊕ O' Π ^ (n - 1)`
(`TauCeti.CyclicAlgebraPresentation`), and assume that `D ⧸ u D` has constant rank `r` over `R`.

Over an `R`-algebra `A` this file considers the submodules `N` of `A ⊗[R] D` stable under left
multiplication by `D`, whose quotient `L` is finite projective of rank `n + r` over `A`, on which
the elements of `O'` have a prescribed determinant polynomial, and which satisfy the two Eisenstein
conditions: `u v` acts as zero on `L`, and `⋀ ^ (n + 1) u` is zero on `L`. We call them Eisenstein
points (`TauCeti.AlgebraicGeometry.IsEisensteinPoint`).

The main result is that the Eisenstein points are the points of the base change along `O → R` of the
Drinfeld local model of `D` (`TauCeti.AlgebraicGeometry.drinfeldDatum`). A point `K` of the latter,
a submodule of `A ⊗[O] D`, corresponds to `N = u • K'`, where `K'` is the preimage of `K` in
`A ⊗[R] D`. We therefore define the Eisenstein model as this base change, and prove that it
represents the Eisenstein points. If `O' / O` is a finite étale torsor under a cyclic group of order
`n` with generator `σ` and the family `b` in the determinant condition spans `O'` over `O`, then
flatness, reducedness of the geometric fibres, smoothness where `π` is invertible and, over a
discrete valuation ring in which the image of `π` is not zero, normality follow from the same
properties of the Drinfeld local model.

## The conditions of Rapoport and Zink

Let `F₀` be a nonarchimedean local field, `F` a finite extension of `F₀`, `O_D` the maximal order of
the division algebra of invariant `1 / n` over `F`, and `R` the ring of integers of a large enough
extension. The definitions above are modelled on the case where `O` and `D` are the base changes to
`R` of `O_F` and `O_D` from the ring of integers of `F₀`. The Eisenstein pair is that of a rank
function with the value `1` at one embedding of `F` and the values `0` and `n` at the others
(`TauCeti.isEisensteinPair_adjoinRoot`), and `r` is `n ^ 2` times the number of embeddings with the
value `n`. The Eisenstein conditions of Rapoport and Zink, which are stated for each embedding of
the maximal unramified subextension, are then equivalent to the two conditions on `u` and `v` above
(`TauCeti.AlgebraicGeometry.range_le_and_exteriorPower_map_eq_zero_iff_actionEigenspace`). For the
rings `O_F` and `O_D` themselves, `TauCeti.AlgebraicGeometry.IsRapoportZinkDetPoint` in
`TauCeti.AlgebraicGeometry.LocalModel.Drinfeld.RapoportZink` is the variant of the moduli problem of
Rapoport and Zink with the determinant condition in place of their rank condition. It is compared
there with the moduli problem here
(`TauCeti.AlgebraicGeometry.isEisensteinPoint_iff_isRapoportZinkDetPoint`).

The determinant condition is imposed for a family `b` in `O'` which generates `O'` as an `O`-algebra
and has `1` in the `R`-span of its image in `D`. The prescribed polynomial is the one of
`D ⧸ u D` times the one of `O'`, with coefficients mapped to `R`.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsEisensteinPoint`: the moduli problem.
* `TauCeti.AlgebraicGeometry.eisensteinDetPoly`: the determinant polynomial in the moduli problem.
* `TauCeti.AlgebraicGeometry.eisensteinGrassmannianMap`: the map `K ↦ u • K'` on all submodules.
* `TauCeti.AlgebraicGeometry.eisensteinPointEquiv`: the bijection between the points of the Drinfeld
  local model and the Eisenstein points.
* `TauCeti.AlgebraicGeometry.eisensteinModel`: the Eisenstein model over `R`.
* `TauCeti.AlgebraicGeometry.eisensteinHomEquiv`: its `A`-points are the Eisenstein points over `A`.
* `TauCeti.AlgebraicGeometry.eisensteinModelBaseChangeIso`: for `O → S → R`, the Eisenstein models
  over `R` of `S ⊗[O] D` and of `D` are isomorphic.

## Main results

* `TauCeti.AlgebraicGeometry.IsEisensteinPoint.map`: Eisenstein points are stable under base change.
* `TauCeti.AlgebraicGeometry.map_eisensteinGrassmannianMap` and
  `TauCeti.AlgebraicGeometry.eisensteinHomEquiv_apply_of_comp`: naturality of the two bijections.
* `TauCeti.AlgebraicGeometry.flat_eisensteinModel_hom`: if `O' / O` is a finite étale torsor under a
  cyclic group of order `n` with generator `σ` and `b` spans `O'` over `O`, then the Eisenstein
  model is flat over `R`.
* `TauCeti.AlgebraicGeometry.geometricallyReduced_eisensteinModel_hom`,
  `TauCeti.AlgebraicGeometry.smooth_pullback_snd_eisensteinModel_hom`: under the same assumptions,
  its geometric fibres are reduced, and it is smooth where `π` is invertible.
* `TauCeti.AlgebraicGeometry.isNormalScheme_eisensteinModel_left`: it is moreover normal if `R` is a
  discrete valuation ring in which the image of `π` is not zero.

## References

* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), Definitions 3.3 and 3.8 and §5 of
  [arXiv:1408.4071v2](https://arxiv.org/abs/1408.4071v2).
-/

public section

universe u

open CategoryTheory Limits _root_.AlgebraicGeometry TensorProduct Module.Grassmannian LinearMap
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

section Eisenstein

variable {R O O' D : Type u} [CommRing R] [CommRing O] [Algebra R O] [Algebra O R]
  [IsScalarTower R O R] [CommRing O'] [Algebra O O'] [Module.Finite O O'] [Module.Projective O O']
  [Ring D] [Algebra O D] [Algebra R D] [IsScalarTower R O D]
  {σ : O' →ₐ[O] O'} {π : O} {n : ℕ} {κ : Type*} [Fintype κ]
  {u v : O} (hE : IsEisensteinPair R u v) (h : CyclicAlgebraPresentation σ π n D) (b : κ → O')

omit [IsScalarTower R O R] in
/-- The determinant polynomial in the moduli problem of the Eisenstein model: the determinant
polynomial of the family `b` on `D ⧸ u D`, times the one on `O'` with coefficients mapped to `R`. -/
noncomputable def eisensteinDetPoly : MvPolynomial κ R :=
  have := h.moduleFinite
  have := h.moduleProjective
  hE.cokerDetPoly (fun k ↦ mulLeft O (h.ι (b k))) *
    MvPolynomial.map (algebraMap O R) (projectiveDetPoly fun k ↦ mulLeft O (b k))

omit [IsScalarTower R O R] in
/-- `TauCeti.AlgebraicGeometry.eisensteinDetPoly` is the product of the determinant polynomial of
`b` on `D ⧸ u D` and the one on `O'`, for any proofs that `D` is finite projective over `O`. -/
theorem eisensteinDetPoly_def [Module.Finite O D] [Module.Projective O D] :
    eisensteinDetPoly hE h b = hE.cokerDetPoly (fun k ↦ mulLeft O (h.ι (b k))) *
      MvPolynomial.map (algebraMap O R) (projectiveDetPoly fun k ↦ mulLeft O (b k)) :=
  (rfl)

variable {A : Type u} [CommRing A] [Algebra R A] {r : ℕ}

/-- **The moduli problem of the Eisenstein model.** A submodule `N` of `A ⊗[R] D` with projective
quotient `L` of rank `n + r` is an Eisenstein point if it is stable under left multiplication by
`D`, the elements `b k` of `O'` have the determinant polynomial
`TauCeti.AlgebraicGeometry.eisensteinDetPoly` on `L`, and the endomorphisms `u v` and
`⋀ ^ (n + 1) u` are zero on `L`. -/
structure IsEisensteinPoint (N : G(n + r, A ⊗[R] D; A)) : Prop where
  /-- `N` is stable under left multiplication by `D`. -/
  mem_invtSubmodule (d : D) :
    N.toSubmodule ∈ Module.End.invtSubmodule ((mulLeft R d).baseChange A)
  /-- The family `b` has the prescribed determinant polynomial on the quotient by `N`. -/
  quotientDetPoly_eq :
    quotientDetPoly N (fun k ↦ mulLeft R (h.ι (b k))) (fun _ ↦ mem_invtSubmodule _) =
      MvPolynomial.map (algebraMap R A) (eisensteinDetPoly hE h b)
  /-- The first Eisenstein condition: the image of `u v` lies in `N`, so `u v` is zero on the
  quotient. -/
  range_le : range ((Algebra.lsmul R R D (u * v)).baseChange A) ≤ N.toSubmodule
  /-- The second Eisenstein condition: `⋀ ^ (n + 1) u` is zero on the quotient by `N`. -/
  exteriorPower_map_eq_zero :
    exteriorPower.map (n + 1) (N.toSubmodule.mapQ N.toSubmodule
      ((Algebra.lsmul R R D u).baseChange A)
      ((Module.End.mem_invtSubmodule _).1
        (N.toSubmodule.mem_invtSubmodule_baseChange_lsmul_iff u |>.2 (mem_invtSubmodule _)))) = 0

omit [IsScalarTower R O R] in
/-- **Base change of Eisenstein points.** The base change of an Eisenstein point over `A` along a
homomorphism `A → B` is an Eisenstein point over `B`. -/
theorem IsEisensteinPoint.map {N : G(n + r, A ⊗[R] D; A)} (hN : IsEisensteinPoint hE h b N)
    {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) :
    IsEisensteinPoint hE h b (Module.Grassmannian.map f N) where
  mem_invtSubmodule d := mem_invtSubmodule_map (hN.mem_invtSubmodule d) f
  quotientDetPoly_eq := by
    rw [quotientDetPoly_map f N _ fun _ ↦ hN.mem_invtSubmodule _, hN.quotientDetPoly_eq,
      MvPolynomial.map_map, f.comp_algebraMap]
  range_le := by
    rw [range_baseChange, Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    simpa using rTensor_mem_map f (hN.range_le ⟨1 ⊗ₜ d, baseChange_tmul ..⟩)
  exteriorPower_map_eq_zero :=
    exteriorPower_map_mapQ_map_eq_zero f
      ((Submodule.mem_invtSubmodule_baseChange_lsmul_iff _ u).2 (hN.mem_invtSubmodule _))
      hN.exteriorPower_map_eq_zero

section Points

variable [Algebra O A] [IsScalarTower O R A]
  (hr : ∀ p, Module.rankAtStalk (R := R) (D ⧸ range (Algebra.lsmul R R D u)) p = r)

/-- The submodule `u • K'` of `A ⊗[R] D` attached to a submodule `K` of `A ⊗[O] D`, where `K'` is
the preimage of `K` under the projection `A ⊗[R] D → A ⊗[O] D`. -/
noncomputable def eisensteinGrassmannianMap (K : G(n, A ⊗[O] D; A)) : G(n + r, A ⊗[R] D; A) :=
  have := h.moduleFinite
  have := h.moduleProjective
  hE.grassmannianMap hr K

/-- `TauCeti.AlgebraicGeometry.eisensteinGrassmannianMap` is
`TauCeti.IsEisensteinPair.grassmannianMap` for the module `D`, for any proofs that `D` is finite
projective over `O`. -/
theorem eisensteinGrassmannianMap_def [Module.Finite O D] [Module.Projective O D]
    (K : G(n, A ⊗[O] D; A)) :
    eisensteinGrassmannianMap hE h hr K = hE.grassmannianMap hr K :=
  (rfl)

/-- The submodule attached to `K` is an Eisenstein point if and only if `K` is a point of the
Drinfeld local model. -/
theorem isEisensteinPoint_eisensteinGrassmannianMap_iff (hb : Algebra.adjoin O (Set.range b) = ⊤)
    (hb₁ : 1 ∈ Submodule.span R (Set.range fun k ↦ h.ι (b k)))
    (K : G(n, A ⊗[O] D; A)) :
    IsEisensteinPoint hE h b (eisensteinGrassmannianMap hE h hr K) ↔
      (drinfeldDatum h b).IsPoint fun _ ↦ K := by
  have := h.moduleFinite
  have := h.moduleProjective
  have := hE.finite_quotient_range_baseChange D A
  have := hE.projective_quotient_range_baseChange D A
  have hmul (d : D) : (mulLeft O d).restrictScalars R = mulLeft R d := by ext; simp
  have hstab (d : D) : (eisensteinGrassmannianMap hE h hr K).toSubmodule ∈
        Module.End.invtSubmodule ((mulLeft R d).baseChange A) ↔
      K.toSubmodule ∈ Module.End.invtSubmodule ((mulLeft O d).baseChange A) := by
    rw [← hmul, eisensteinGrassmannianMap_def]
    exact hE.grassmannianMap_mem_invtSubmodule_iff hr (mulLeft O d) K
  have hle :=
    (hE.exists_grassmannianMap_eq_iff hr (eisensteinGrassmannianMap hE h hr K)).1
      ⟨K, (eisensteinGrassmannianMap_def hE h hr K).symm⟩
  -- the determinant polynomials of the two quotients differ by a nonzerodivisor
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hb₁
  have hreg := hE.map_cokerDetPoly_mem_nonZeroDivisors (φ := fun k ↦ mulLeft O (h.ι (b k)))
    (c := c) (by ext x; simpa [Finset.sum_mul] using congr($hc * x)) A
  have hdet (hK : ∀ k, K.toSubmodule ∈
      Module.End.invtSubmodule ((mulLeft O (h.ι (b k))).baseChange A)) :
      quotientDetPoly (eisensteinGrassmannianMap hE h hr K) (fun k ↦ mulLeft R (h.ι (b k)))
          (fun k ↦ (hstab _).2 (hK k)) =
        MvPolynomial.map (algebraMap R A) (eisensteinDetPoly hE h b) ↔
      quotientDetPoly K (fun k ↦ mulLeft O (h.ι (b k))) hK =
        MvPolynomial.map (algebraMap O A) (projectiveDetPoly fun k ↦ mulLeft O (b k)) := by
    have := hE.quotientDetPoly_grassmannianMap hr (fun k ↦ mulLeft O (h.ι (b k))) K hK
    simp only [hmul, ← eisensteinGrassmannianMap_def hE h hr] at this
    rw [eisensteinDetPoly_def, map_mul, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq,
      mul_comm (MvPolynomial.map _ (hE.cokerDetPoly _))]
    exact (Eq.congr_left this).trans (mul_cancel_right_mem_nonZeroDivisors hreg)
  rw [isPoint_drinfeldDatum_iff h hb]
  constructor
  · intro H
    exact ⟨fun d ↦ (hstab d).1 (H.mem_invtSubmodule d), (hdet _).1 H.quotientDetPoly_eq⟩
  · rintro ⟨hK, hd⟩
    exact ⟨fun d ↦ (hstab d).2 (hK d), (hdet _).2 hd, hle.1,
      (exteriorPower_map_mapQ_eq_zero_iff (hE.rankAtStalk_quotient_range_baseChange D A hr) _ _).2
        hle.2⟩

/-- Every Eisenstein point is attached to some submodule of `A ⊗[O] D`. -/
theorem exists_eisensteinGrassmannianMap_eq {N : G(n + r, A ⊗[R] D; A)}
    (hN : IsEisensteinPoint hE h b N) :
    ∃ K, eisensteinGrassmannianMap hE h hr K = N := by
  have := h.moduleFinite
  have := h.moduleProjective
  have := hE.finite_quotient_range_baseChange D A
  have := hE.projective_quotient_range_baseChange D A
  simp only [eisensteinGrassmannianMap_def]
  exact (hE.exists_grassmannianMap_eq_iff hr N).2 ⟨hN.range_le,
    (exteriorPower_map_mapQ_eq_zero_iff (hE.rankAtStalk_quotient_range_baseChange D A hr) N _).1
      hN.exteriorPower_map_eq_zero⟩

/-- A submodule `K` of `A ⊗[O] D` is determined by the submodule of `A ⊗[R] D` attached to it. -/
theorem eisensteinGrassmannianMap_injective :
    Function.Injective
      (eisensteinGrassmannianMap hE h hr : G(n, A ⊗[O] D; A) → G(n + r, A ⊗[R] D; A)) := by
  have := h.moduleFinite
  have := h.moduleProjective
  simpa only [funext (eisensteinGrassmannianMap_def hE h hr)] using hE.grassmannianMap_injective hr

/-- The submodule underlying `TauCeti.AlgebraicGeometry.eisensteinGrassmannianMap`. -/
@[simp]
theorem toSubmodule_eisensteinGrassmannianMap [IsScalarTower R O A] (K : G(n, A ⊗[O] D; A)) :
    (eisensteinGrassmannianMap hE h hr K).toSubmodule =
      (K.toSubmodule.comap (TensorProduct.mapOfCompatibleSMul O R A A D)).map
        ((Algebra.lsmul R R D u).baseChange A) := by
  have := h.moduleFinite
  have := h.moduleProjective
  rw [eisensteinGrassmannianMap_def, hE.toSubmodule_grassmannianMap hr K]

/-- The map `TauCeti.AlgebraicGeometry.eisensteinGrassmannianMap` commutes with base change along a
homomorphism `A → B`. -/
@[simp]
theorem map_eisensteinGrassmannianMap {B : Type u} [CommRing B] [Algebra R B] [Algebra O B]
    [IsScalarTower O R B] (f : A →ₐ[R] B) (K : G(n, A ⊗[O] D; A)) :
    map f (eisensteinGrassmannianMap hE h hr K) =
      eisensteinGrassmannianMap hE h hr (map (f.restrictScalars O) K) := by
  have := h.moduleFinite
  have := h.moduleProjective
  rw [eisensteinGrassmannianMap_def, eisensteinGrassmannianMap_def, hE.map_grassmannianMap hr f K]

/-- **The points of the Drinfeld local model are the Eisenstein points.** The bijection sends a
submodule `K` of `A ⊗[O] D` to `u` times its preimage in `A ⊗[R] D`. -/
noncomputable def eisensteinPointEquiv (hb : Algebra.adjoin O (Set.range b) = ⊤)
    (hb₁ : 1 ∈ Submodule.span R (Set.range fun k ↦ h.ι (b k))) :
    {K : G(n, A ⊗[O] D; A) // (drinfeldDatum h b).IsPoint fun _ ↦ K} ≃
      {N : G(n + r, A ⊗[R] D; A) // IsEisensteinPoint hE h b N} :=
  have hiff := isEisensteinPoint_eisensteinGrassmannianMap_iff (A := A) hE h b hr hb hb₁
  .ofBijective (Subtype.map (eisensteinGrassmannianMap hE h hr) fun K ↦ (hiff K).2)
    ⟨Subtype.map_injective _ (eisensteinGrassmannianMap_injective hE h hr), fun N ↦ by
      obtain ⟨K, hK⟩ := exists_eisensteinGrassmannianMap_eq hE h b hr N.property
      exact ⟨⟨K, (hiff K).1 (hK ▸ N.property)⟩, Subtype.ext hK⟩⟩

/-- The bijection `TauCeti.AlgebraicGeometry.eisensteinPointEquiv` is given by
`TauCeti.AlgebraicGeometry.eisensteinGrassmannianMap`. -/
@[simp]
theorem eisensteinPointEquiv_apply_val (hb : Algebra.adjoin O (Set.range b) = ⊤)
    (hb₁ : 1 ∈ Submodule.span R (Set.range fun k ↦ h.ι (b k)))
    (K : {K : G(n, A ⊗[O] D; A) // (drinfeldDatum h b).IsPoint fun _ ↦ K}) :
    (eisensteinPointEquiv hE h b hr hb hb₁ K).val = eisensteinGrassmannianMap hE h hr K.val :=
  (rfl)

/-- The inverse of `TauCeti.AlgebraicGeometry.eisensteinPointEquiv` sends an Eisenstein point `N` to
the submodule to which `N` is attached. -/
@[simp]
theorem eisensteinGrassmannianMap_eisensteinPointEquiv_symm_val
    (hb : Algebra.adjoin O (Set.range b) = ⊤)
    (hb₁ : 1 ∈ Submodule.span R (Set.range fun k ↦ h.ι (b k)))
    (N : {N : G(n + r, A ⊗[R] D; A) // IsEisensteinPoint hE h b N}) :
    eisensteinGrassmannianMap hE h hr ((eisensteinPointEquiv hE h b hr hb hb₁).symm N).val =
      N.val := by
  rw [← eisensteinPointEquiv_apply_val hE h b hr hb hb₁, Equiv.apply_symm_apply]

end Points

section Model

omit [Algebra R O] [IsScalarTower R O R] [Algebra R D] [IsScalarTower R O D] in
variable (R) in
/-- **The Eisenstein model** over `R`: the base change along `O → R` of the Drinfeld local model of
`D`. It represents the Eisenstein points of an Eisenstein pair for `O → R`, under the hypotheses of
`TauCeti.AlgebraicGeometry.eisensteinHomEquiv`. -/
noncomputable abbrev eisensteinModel : Over (Spec (.of R)) :=
  ((drinfeldDatum h b).baseChange R).scheme

variable (hr : ∀ p, Module.rankAtStalk (R := R) (D ⧸ range (Algebra.lsmul R R D u)) p = r)
  (hb : Algebra.adjoin O (Set.range b) = ⊤)
  (hb₁ : 1 ∈ Submodule.span R (Set.range fun k ↦ h.ι (b k)))

/-- **The universal property of the Eisenstein model.** Its `A`-points are the Eisenstein points
over `A`. -/
noncomputable def eisensteinHomEquiv :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ eisensteinModel R h b) ≃
      {N : G(n + r, A ⊗[R] D; A) // IsEisensteinPoint hE h b N} :=
  letI : Algebra O A := Algebra.restrictScalars O R A
  haveI : IsScalarTower O R A := IsScalarTower.restrictScalars O R A
  NaiveModelDatum.homEquiv.trans <|
    ((drinfeldDatum h b).pointsBaseChangeEquiv R A).trans <|
    -- a period of the chain has one lattice, so a family of submodules is its component at `0`
    ((Equiv.funUnique (Fin 1) _).subtypeEquiv fun N ↦ by
      exact iff_of_eq (congrArg _ (eq_const_of_unique N))).trans <|
    eisensteinPointEquiv hE h b hr hb hb₁

/-- The Eisenstein point of a morphism `g : Spec A → eisensteinModel R h b` is attached to the
submodule of `A ⊗[O] D` which `g` gives as a point of the Drinfeld local model after base change. -/
theorem eisensteinHomEquiv_apply_val [Algebra O A] [IsScalarTower O R A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ eisensteinModel R h b) :
    (eisensteinHomEquiv hE h b hr hb hb₁ g).val =
      eisensteinGrassmannianMap hE h hr
        (baseChangeEquiv R ((NaiveModelDatum.homEquiv g).val 0)) := by
  obtain rfl : ‹Algebra O A› = Algebra.restrictScalars O R A :=
    Algebra.algebra_ext _ _ fun x ↦ IsScalarTower.algebraMap_apply O R A x
  simp [eisensteinHomEquiv]

/-- The universal property of the Eisenstein model is natural in `A`. -/
theorem eisensteinHomEquiv_apply_of_comp {B : Type u} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ eisensteinModel R h b)
    (g' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶ eisensteinModel R h b)
    (hg : Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫ g.left = g'.left) :
    (eisensteinHomEquiv hE h b hr hb hb₁ g').val =
      map f (eisensteinHomEquiv hE h b hr hb hb₁ g).val := by
  let _ : Algebra O A := Algebra.restrictScalars O R A
  let _ : Algebra O B := Algebra.restrictScalars O R B
  have : IsScalarTower O R A := IsScalarTower.restrictScalars O R A
  have : IsScalarTower O R B := IsScalarTower.restrictScalars O R B
  rw [eisensteinHomEquiv_apply_val, eisensteinHomEquiv_apply_val,
    NaiveModelDatum.homEquiv_apply_of_comp f g g' hg, baseChangeEquiv_map,
    map_eisensteinGrassmannianMap]

end Model

end Eisenstein

section BaseChange

variable {O O' D : Type u} [CommRing O] [CommRing O'] [Algebra O O'] [Ring D] [Algebra O D]
  [Module.Finite O O'] [Module.Projective O O'] {σ : O' →ₐ[O] O'} {π : O} {n : ℕ} {κ : Type*}
  [Fintype κ] (h : CyclicAlgebraPresentation σ π n D) (b : κ → O') (S R : Type u) [CommRing S]
  [Algebra O S] [CommRing R] [Algebra O R] [Algebra S R] [IsScalarTower O S R]

/-- **The Eisenstein model depends only on the base change of `D` to `R`.** For `O → S → R`, the
Eisenstein models over `R` of `S ⊗[O] D` and of `D` are isomorphic. -/
noncomputable def eisensteinModelBaseChangeIso :
    eisensteinModel R (h.baseChange S) (fun k ↦ 1 ⊗ₜ b k) ≅ eisensteinModel R h b :=
  eqToIso (by rw [eisensteinModel, ← baseChange_drinfeldDatum]) ≪≫
    (drinfeldDatum h b).baseChangeBaseChangeIso S R

variable {S R} {A : Type u} [CommRing A] [Algebra R A] [Algebra S A] [Algebra O A]
  [IsScalarTower O S A] [IsScalarTower S R A] [IsScalarTower O R A]

private theorem toSubmodule_homEquiv_comp_eqToIso_trans_inv {τ β : Type*}
    {E : NaiveModelDatum S (S ⊗[O] D) 1 κ τ β} {E₀ : NaiveModelDatum O D 1 κ τ β}
    (hE : E₀.baseChange S = E)
    (hE' : (E.baseChange R).scheme = ((E₀.baseChange S).baseChange R).scheme)
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ (E₀.baseChange R).scheme)
    (i : Fin 1) :
    (baseChangeEquiv S (baseChangeEquiv R ((NaiveModelDatum.homEquiv (g ≫
      (eqToIso hE' ≪≫ E₀.baseChangeBaseChangeIso S R).inv)).val i))).toSubmodule =
        (baseChangeEquiv R ((NaiveModelDatum.homEquiv g).val i)).toSubmodule := by
  subst hE
  simpa using congrArg toSubmodule
    (E₀.homEquiv_comp_baseChangeBaseChangeIso_inv S g i)

/-- **The isomorphism `TauCeti.AlgebraicGeometry.eisensteinModelBaseChangeIso` on points.** For a
morphism `g` from `Spec A` to the Eisenstein model of `D`, the submodule of
`A ⊗[R] (R ⊗[S] (S ⊗[O] D))` of its composite with the inverse and the submodule of
`A ⊗[R] (R ⊗[O] D)` of `g` have the same image in `A ⊗[O] D`. -/
theorem homEquiv_comp_eisensteinModelBaseChangeIso_inv
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ eisensteinModel R h b)
    (i : Fin 1) :
    baseChangeEquiv S (baseChangeEquiv R ((NaiveModelDatum.homEquiv
      (g ≫ (eisensteinModelBaseChangeIso h b S R).inv)).val i)) =
        baseChangeEquiv R ((NaiveModelDatum.homEquiv g).val i) :=
  Module.Grassmannian.ext <|
    toSubmodule_homEquiv_comp_eqToIso_trans_inv (baseChange_drinfeldDatum h b S) _ g i

end BaseChange

section Geometry

variable {O O' D : Type u} [CommRing O] [CommRing O'] [Algebra O O'] [Ring D] [Algebra O D]
  {π : O} {n : ℕ} {κ : Type*} [Fintype κ] (R : Type u) [CommRing R] [Algebra O R]
  [Module.Finite O O'] [Module.Projective O O']

/-- The Eisenstein model is projective over `R`. -/
instance isProjectiveOver_eisensteinModel_left {σ : O' →ₐ[O] O'}
    (h : CyclicAlgebraPresentation σ π n D) (b : κ → O') :
    (eisensteinModel R h b).left.IsProjectiveOver R :=
  have := h.moduleFinite
  inferInstance

variable {G : Type*} [Group G] [Finite G] [MulSemiringAction G O'] [SMulCommClass G O O']
  [Algebra.IsFiniteEtaleTorsor G O O'] {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
  (hn : orderOf g = n) (h : CyclicAlgebraPresentation (MulSemiringAction.toAlgHom O O' g) π n D)
  {b : κ → O'} (hb : Submodule.span O (Set.range b) = ⊤)

include hg hn hb

/-- **The Eisenstein model is flat over `R`** if `O' / O` is a finite étale torsor under a cyclic
group of order `n` whose generator `g` gives the endomorphism `σ` of the presentation of `D`, and
the family `b` spans `O'` as an `O`-module. -/
theorem flat_eisensteinModel_hom : Flat (eisensteinModel R h b).hom :=
  MorphismProperty.of_isPullback ((drinfeldDatum h b).isPullback_baseChangeHom R)
    (flat_drinfeldDatum_scheme_hom hg hn h hb)

/-- The Eisenstein model has reduced geometric fibres over `R` if `O' / O` is a finite étale torsor
under a cyclic group of order `n` with generator `g`, which gives the endomorphism `σ` of the
presentation of `D`, and the family `b` spans `O'` as an `O`-module. -/
theorem geometricallyReduced_eisensteinModel_hom :
    GeometricallyReduced (eisensteinModel R h b).hom :=
  MorphismProperty.of_isPullback ((drinfeldDatum h b).isPullback_baseChangeHom R)
    (geometricallyReduced_drinfeldDatum_scheme_hom hg hn h hb)

/-- The Eisenstein model is smooth where `π` is invertible: its base change to an `R`-algebra `K` in
which `π` is a unit is smooth over `K`. Here `O' / O` is a finite étale torsor under a cyclic group
of order `n` with generator `g`, which gives the endomorphism `σ` of the presentation of `D`, and
the family `b` spans `O'` as an `O`-module. -/
theorem smooth_pullback_snd_eisensteinModel_hom {K : Type u} [CommRing K] [Algebra R K]
    (hπ : IsUnit (algebraMap R K (algebraMap O R π))) :
    Smooth (pullback.snd (eisensteinModel R h b).hom (Spec.algebraMap R K)) := by
  let _ : Algebra O K := Algebra.restrictScalars O R K
  have : IsScalarTower O R K := IsScalarTower.restrictScalars O R K
  rw [← IsScalarTower.algebraMap_apply] at hπ
  have := smooth_pullback_snd_drinfeldDatum_scheme_hom hg hn h hb hπ
  rw [← ((drinfeldDatum h b).isPullback_fst_comp_baseChangeHom R K).isoPullback_hom_snd]
  infer_instance

/-- The base change of the Eisenstein model to a discrete valuation ring over `R` in which the image
of `π` is not zero is normal, if `O' / O` is a finite étale torsor under a cyclic group of order `n`
with generator `g`, which gives the endomorphism `σ` of the presentation of `D`, and the family `b`
spans `O'` as an `O`-module. -/
theorem isNormalScheme_pullback_eisensteinModel_hom
    (S : Type u) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
    (hπ : algebraMap R S (algebraMap O R π) ≠ 0) :
    IsNormalScheme (pullback (eisensteinModel R h b).hom (Spec.algebraMap R S)) := by
  let _ : Algebra O S := Algebra.restrictScalars O R S
  have : IsScalarTower O R S := IsScalarTower.restrictScalars O R S
  rw [← IsScalarTower.algebraMap_apply] at hπ
  have := isNormalScheme_pullback_drinfeldDatum_scheme_hom hg hn h hb S hπ
  exact .of_isOpenImmersion
    ((drinfeldDatum h b).isPullback_fst_comp_baseChangeHom R S).isoPullback.hom

/-- The Eisenstein model over a discrete valuation ring `R` in which the image of `π` is not zero is
normal, if `O' / O` is a finite étale torsor under a cyclic group of order `n` with generator `g`,
which gives the endomorphism `σ` of the presentation of `D`, and the family `b` spans `O'` as an
`O`-module. -/
theorem isNormalScheme_eisensteinModel_left [IsDomain R] [IsDiscreteValuationRing R]
    (hπ : algebraMap O R π ≠ 0) : IsNormalScheme (eisensteinModel R h b).left := by
  have := isNormalScheme_pullback_drinfeldDatum_scheme_hom hg hn h hb R hπ
  exact .of_isOpenImmersion ((drinfeldDatum h b).isPullback_baseChangeHom R).isoPullback.hom

end Geometry

end TauCeti.AlgebraicGeometry
