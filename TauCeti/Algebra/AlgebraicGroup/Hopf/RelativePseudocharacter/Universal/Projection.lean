/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.RelativePseudocharacter.Projection
public import TauCeti.Algebra.AlgebraicGroup.Hopf.RelativePseudocharacter.Universal.Basic
import TauCeti.RingTheory.Ideal.Maps

/-!
# The universal algebra of pseudocharacters with prescribed finite projection

Let `H` be an affine group over a commutative ring `O`, let `N → H` be a homomorphism of affine
groups, and let `π : H → Q` be a homomorphism to a finite constant monoid that is trivial on `N`.
The main example is `Q = H / H⁰` and `N = H⁰`. For a homomorphism `η : Γ → Q`, this file constructs
the commutative `O`-algebra that represents the relative pseudocharacters of `Γ` with the
projection `η`. It is the quotient of the universal algebra of all relative pseudocharacters by the
equations `Θ₁(e_{η(γ)})(γ) = 1`, where `e_q` is the indicator function of the preimage of `q` in
`H`. The equations for the idempotents in several variables follow.

So the functor of the relative pseudocharacters with the projection `η` is a closed subfunctor of
the functor of all relative pseudocharacters. Two different homomorphisms `η` and `η'` have disjoint
subfunctors: the sum of their ideals is the unit ideal.

No surjectivity of `π`, and no reductivity, finiteness or continuity is imposed.

## Main declarations

* `TauCeti.HopfAlgebra.RelativePseudocharacter.projectionIdeal`: the ideal of the equations for `η`.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.projectionIdeal_le_iff`: an ideal contains it exactly
  when it contains the equations.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.projectionIdeal_le_ker_iff`: a homomorphism is zero
  on this ideal exactly when its relative pseudocharacter has the projection `η`.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.ProjectedUniversalAlgebra`: the representing algebra.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.projectedHomEquiv`: the representing bijection.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.isCoprime_projectionIdeal`: the ideals of different
  homomorphisms are coprime.

## References

* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Definition 3.1 and Theorem 3.20.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.3](https://arxiv.org/abs/2102.13459)
-/

public section

noncomputable section

namespace TauCeti.HopfAlgebra.RelativePseudocharacter

universe u v w

variable {O : Type u} {C : Type v} {N : Type w} [CommRing O] [CommSemiring C] [HopfAlgebra O C]
  [CommSemiring N] [Bialgebra O N] {Q : Type*} [Monoid Q] [Finite Q]
  {r : C →ₐc[O] N} {p : ConstantGroup.coordinateRing O Q →ₐc[O] C}
  (hp : ∀ x, r (p x) = algebraMap O N (Coalgebra.counit x))
  {Γ Γ' Γ'' : Type*} [MulOne Γ] [MulOne Γ'] [MulOne Γ'']

/-! ### The ideal of the component equations -/

/-- The ideal of the universal algebra that the equations `Θ₁(e_{η(γ)})(γ) = 1` for the universal
relative pseudocharacter `Θ` generate. -/
def projectionIdeal (η : Γ →* Q) : Ideal (UniversalAlgebra r Γ) :=
  Ideal.span (Set.range fun γ : Γ ↦
    (universal r Γ).toAlgHom 1 (componentIdempotent hp fun _ ↦ η γ) (fun _ ↦ γ) - 1)

/-- The equations for `η` are in the ideal of `η`. -/
theorem toAlgHom_componentIdempotent_sub_one_mem_projectionIdeal (η : Γ →* Q) (γ : Γ) :
    (universal r Γ).toAlgHom 1 (componentIdempotent hp fun _ ↦ η γ) (fun _ ↦ γ) - 1 ∈
      projectionIdeal hp η :=
  Ideal.subset_span ⟨γ, rfl⟩

variable {hp} in
/-- An ideal contains the ideal of `η` exactly when it contains the equations for `η`. -/
theorem projectionIdeal_le_iff {η : Γ →* Q} {I : Ideal (UniversalAlgebra r Γ)} :
    projectionIdeal hp η ≤ I ↔ ∀ γ : Γ,
      (universal r Γ).toAlgHom 1 (componentIdempotent hp fun _ ↦ η γ) (fun _ ↦ γ) - 1 ∈ I := by
  simp only [projectionIdeal, Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe]

section Semiring

variable {A B : Type*} [Semiring A] [Algebra O A] [Semiring B] [Algebra O B] [DecidableEq Q]

variable {hp} in
/-- A homomorphism from the universal algebra is zero on the ideal of `η` exactly when its relative
pseudocharacter has the projection `η`. -/
theorem projectionIdeal_le_ker_iff {η : Γ →* Q} {ψ : UniversalAlgebra r Γ →ₐ[O] A} :
    projectionIdeal hp η ≤ RingHom.ker ψ.toRingHom ↔ (homEquiv ψ).HasProjection hp η := by
  simp only [projectionIdeal_le_iff, hasProjection_iff, RingHom.sub_mem_ker_iff_eq,
    homEquiv_toAlgHom_apply]
  simp

end Semiring

/-- When `Q` is trivial, for example for connected `H` and `Q = H / H⁰`, there are no equations. -/
@[simp]
theorem projectionIdeal_of_subsingleton [Subsingleton Q] (η : Γ →* Q) :
    projectionIdeal hp η = ⊥ := by
  classical
  refine le_bot_iff.mp <| (projectionIdeal_le_ker_iff (ψ := AlgHom.id O _)).mpr
    (hasProjection_of_subsingleton _ η) |>.trans fun b hb ↦ ?_
  simpa using hb

/-- **Different homomorphisms have disjoint subfunctors.** If `η ≠ η'`, then the ideals of `η` and
`η'` are coprime. So over a nonzero algebra no relative pseudocharacter has both projections. -/
theorem isCoprime_projectionIdeal {η η' : Γ →* Q} (h : η ≠ η') :
    IsCoprime (projectionIdeal hp η) (projectionIdeal hp η') := by
  obtain ⟨γ, hγ⟩ := DFunLike.ne_iff.mp h
  let e (q : Q) := (universal r Γ).toAlgHom 1 (componentIdempotent hp fun _ ↦ q) (fun _ ↦ γ)
  have := Fintype.ofFinite Q
  have he : e (η γ) * e (η' γ) = 0 := by
    have hortho := (completeOrthogonalIdempotents_componentIdempotent (ι := Fin 1) hp).ortho
      (i := fun _ ↦ η γ) (j := fun _ ↦ η' γ) fun hq ↦ hγ (congrFun hq 0)
    simpa [e] using congrArg (fun f ↦ (universal r Γ).toAlgHom 1 f fun _ ↦ γ) hortho
  have hη (η : Γ →* Q) : e (η γ) - 1 ∈ projectionIdeal hp η :=
    toAlgHom_componentIdempotent_sub_one_mem_projectionIdeal hp η γ
  refine Ideal.isCoprime_iff_exists.mpr
    ⟨_, neg_mem (hη η), _, neg_mem (Ideal.mul_mem_left _ (e (η γ)) (hη η')), ?_⟩
  linear_combination -he

/-- The homomorphism of universal algebras that `g : Γ → Γ'` induces sends the equations for
`η' ∘ g` to equations for `η'`. -/
theorem projectionIdeal_le_comap_map {η : Γ →* Q} {η' : Γ' →* Q} (g : Γ →* Γ')
    (hg : η'.comp g = η) :
    projectionIdeal hp η ≤ (projectionIdeal hp η').comap (UniversalAlgebra.map r g) := by
  subst hg
  refine projectionIdeal_le_iff.mpr fun γ ↦ Ideal.mem_comap.mpr ?_
  rw [RingHom.coe_coe, map_sub, map_one, UniversalAlgebra.map_universal]
  exact toAlgHom_componentIdempotent_sub_one_mem_projectionIdeal hp η' (g γ)

/-! ### The representing algebra -/

/-- The algebra that represents the relative pseudocharacters of `Γ` with the projection `η`
(`projectedHomEquiv`): the quotient of the universal algebra by the equations for `η`. -/
abbrev ProjectedUniversalAlgebra (η : Γ →* Q) : Type _ :=
  UniversalAlgebra r Γ ⧸ projectionIdeal hp η

/-- The universal relative pseudocharacter with the projection `η`: the image of the universal
relative pseudocharacter under the quotient map. -/
def projectedUniversal (η : Γ →* Q) :
    RelativePseudocharacter r Γ (ProjectedUniversalAlgebra hp η) :=
  (universal r Γ).map (Ideal.Quotient.mkₐ O (projectionIdeal hp η))

/-- The quotient map corresponds to the universal relative pseudocharacter with the projection
`η`. -/
@[simp]
theorem homEquiv_mkₐ (η : Γ →* Q) :
    homEquiv (Ideal.Quotient.mkₐ O (projectionIdeal hp η)) = projectedUniversal hp η :=
  homEquiv_apply _

/-- The value of the universal relative pseudocharacter with the projection `η` is the class of the
value of the universal relative pseudocharacter. -/
theorem projectedUniversal_apply (η : Γ →* Q) {n : ℕ} (f : r.tupleInvariantsAlong (Fin n))
    (γ : Fin n → Γ) : (projectedUniversal hp η).toAlgHom n f γ =
      Ideal.Quotient.mk (projectionIdeal hp η) ((universal r Γ).toAlgHom n f γ) := by
  rw [projectedUniversal, map_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- Each element of the representing algebra is a value of the universal relative pseudocharacter
with the projection `η`. -/
theorem exists_projectedUniversal_eq {η : Γ →* Q} (b : ProjectedUniversalAlgebra (r := r) hp η) :
    ∃ (n : ℕ) (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ),
      (projectedUniversal hp η).toAlgHom n f γ = b := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨n, f, γ, rfl⟩ := exists_universal_eq b
  exact ⟨n, f, γ, projectedUniversal_apply hp η f γ⟩

/-- The homomorphism of representing algebras that a homomorphism `g : Γ → Γ'` over `Q` induces. It
represents the restriction along `g`. -/
def ProjectedUniversalAlgebra.map {η : Γ →* Q} {η' : Γ' →* Q} (g : Γ →* Γ')
    (hg : η'.comp g = η) :
    ProjectedUniversalAlgebra (r := r) hp η →ₐ[O] ProjectedUniversalAlgebra (r := r) hp η' :=
  Ideal.quotientMapₐ _ (UniversalAlgebra.map r g) (projectionIdeal_le_comap_map hp g hg)

@[simp]
theorem ProjectedUniversalAlgebra.map_mk {η : Γ →* Q} {η' : Γ' →* Q} (g : Γ →* Γ')
    (hg : η'.comp g = η) (b : UniversalAlgebra r Γ) :
    map hp g hg (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (UniversalAlgebra.map r g b) :=
  (rfl)

/-- The homomorphism that `g` induces sends the universal value at `γ` to the one at `g ∘ γ`. -/
@[simp]
theorem ProjectedUniversalAlgebra.map_projectedUniversal {η : Γ →* Q} {η' : Γ' →* Q} (g : Γ →* Γ')
    (hg : η'.comp g = η) {n : ℕ} (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    map hp g hg ((projectedUniversal hp η).toAlgHom n f γ) =
      (projectedUniversal hp η').toAlgHom n f (g ∘ γ) := by
  rw [projectedUniversal_apply, projectedUniversal_apply, map_mk, UniversalAlgebra.map_universal]

variable {hp} in
/-- Two homomorphisms from the representing algebra are equal if they agree on the values of the
universal relative pseudocharacter with the projection `η`. -/
@[ext]
theorem ProjectedUniversalAlgebra.algHom_ext {η : Γ →* Q} {A : Type*} [Semiring A] [Algebra O A]
    {φ ψ : ProjectedUniversalAlgebra (r := r) hp η →ₐ[O] A}
    (h : ∀ n (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ),
      φ ((projectedUniversal hp η).toAlgHom n f γ) =
        ψ ((projectedUniversal hp η).toAlgHom n f γ)) : φ = ψ :=
  AlgHom.ext fun b ↦ by
    obtain ⟨n, f, γ, rfl⟩ := exists_projectedUniversal_eq hp b
    exact h n f γ

@[simp]
theorem ProjectedUniversalAlgebra.map_id (η : Γ →* Q) :
    map hp (MonoidHom.id Γ) (MonoidHom.comp_id η) =
      AlgHom.id O (ProjectedUniversalAlgebra (r := r) hp η) :=
  algHom_ext fun n f γ ↦ by simp

theorem ProjectedUniversalAlgebra.map_comp {η : Γ →* Q} {η' : Γ' →* Q} {η'' : Γ'' →* Q}
    (g' : Γ' →* Γ'') (hg' : η''.comp g' = η') (g : Γ →* Γ') (hg : η'.comp g = η) :
    map (r := r) hp (g'.comp g) (by rw [← MonoidHom.comp_assoc, hg', hg]) =
      (map hp g' hg').comp (map hp g hg) :=
  algHom_ext fun n f γ ↦ by simp [Function.comp_assoc]

/-- Two successive induced homomorphisms agree with the one that the composite induces. -/
@[simp]
theorem ProjectedUniversalAlgebra.map_map {η : Γ →* Q} {η' : Γ' →* Q} {η'' : Γ'' →* Q}
    (g' : Γ' →* Γ'') (hg' : η''.comp g' = η') (g : Γ →* Γ') (hg : η'.comp g = η)
    (b : ProjectedUniversalAlgebra (r := r) hp η) :
    map hp g' hg' (map hp g hg b) =
      map hp (g'.comp g) (by rw [← MonoidHom.comp_assoc, hg', hg]) b :=
  (AlgHom.congr_fun (map_comp hp g' hg' g hg) b).symm

/-! ### The representing bijection -/

section HomEquiv

variable {hp} [DecidableEq Q] {η : Γ →* Q}

variable (hp η) in
/-- The universal relative pseudocharacter with the projection `η` has the projection `η`. -/
theorem hasProjection_projectedUniversal :
    (projectedUniversal (r := r) hp η).HasProjection hp η := by
  rw [projectedUniversal, ← homEquiv_apply, ← projectionIdeal_le_ker_iff]
  exact (Ideal.mk_ker (I := projectionIdeal hp η)).ge

variable {A B : Type*} [Semiring A] [Algebra O A] [Semiring B] [Algebra O B]

/-- **The quotient represents relative pseudocharacters with prescribed projection.** For each
`O`-algebra `A`, the homomorphisms from the quotient of the universal algebra by the equations for
`η` to `A` are in bijection with the relative pseudocharacters of `Γ` with values in `A` that have
the projection `η`. A homomorphism `ψ` gives the image of the universal one under `ψ`. -/
def projectedHomEquiv : (ProjectedUniversalAlgebra (r := r) hp η →ₐ[O] A) ≃
    {Θ : RelativePseudocharacter r Γ A // Θ.HasProjection hp η} where
  toFun ψ := ⟨(projectedUniversal hp η).map ψ, (hasProjection_projectedUniversal hp η).map ψ⟩
  invFun Θ := Ideal.Quotient.liftₐ (projectionIdeal hp η) (homEquiv.symm Θ.val) fun _ hb ↦
    RingHom.mem_ker.mp <| projectionIdeal_le_ker_iff.mpr
      ((homEquiv.apply_symm_apply Θ.val).symm ▸ Θ.property) hb
  left_inv _ := Ideal.Quotient.algHom_ext _ <| (Ideal.Quotient.liftₐ_comp _ _ _).trans <|
    homEquiv.symm_apply_eq.mpr ((map_map _ _ _).trans (homEquiv_apply _).symm)
  right_inv Θ := Subtype.ext <| (map_map _ _ _).trans <|
    (congrArg (map · (universal r Γ)) (Ideal.Quotient.liftₐ_comp _ _ _)).trans
      (map_homEquiv_symm_universal Θ.val)

/-- The relative pseudocharacter of `ψ` is the image under `ψ` of the universal one with the
projection `η`. -/
theorem coe_projectedHomEquiv (ψ : ProjectedUniversalAlgebra (r := r) hp η →ₐ[O] A) :
    (projectedHomEquiv ψ).val = (projectedUniversal hp η).map ψ :=
  (rfl)

/-- The values of the relative pseudocharacter of `ψ` are the values of `ψ` at the universal
values. -/
@[simp]
theorem projectedHomEquiv_toAlgHom_apply (ψ : ProjectedUniversalAlgebra (r := r) hp η →ₐ[O] A)
    {n : ℕ} (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    (projectedHomEquiv ψ).val.toAlgHom n f γ = ψ ((projectedUniversal hp η).toAlgHom n f γ) := by
  rw [coe_projectedHomEquiv, map_apply]

/-- On homomorphisms, the inclusion of the relative pseudocharacters with the projection `η` into
all relative pseudocharacters is the composition with the quotient map. -/
theorem homEquiv_comp_mkₐ (ψ : ProjectedUniversalAlgebra (r := r) hp η →ₐ[O] A) :
    homEquiv (ψ.comp (Ideal.Quotient.mkₐ O (projectionIdeal hp η))) =
      (projectedHomEquiv ψ).val := by
  rw [coe_projectedHomEquiv, projectedUniversal, map_map, homEquiv_apply]

/-- The homomorphism of `Θ` sends the class of `b` to the value of the homomorphism of `Θ` on the
universal algebra of all relative pseudocharacters. -/
@[simp]
theorem projectedHomEquiv_symm_mk (Θ : {Θ : RelativePseudocharacter r Γ A // Θ.HasProjection hp η})
    (b : UniversalAlgebra r Γ) :
    projectedHomEquiv.symm Θ (Ideal.Quotient.mk _ b) = homEquiv.symm Θ.val b :=
  (rfl)

/-- The homomorphism of `Θ` sends the universal values to the values of `Θ`. -/
@[simp]
theorem projectedHomEquiv_symm_projectedUniversal
    (Θ : {Θ : RelativePseudocharacter r Γ A // Θ.HasProjection hp η}) {n : ℕ}
    (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    projectedHomEquiv.symm Θ ((projectedUniversal hp η).toAlgHom n f γ) = Θ.val.toAlgHom n f γ := by
  rw [projectedUniversal_apply, projectedHomEquiv_symm_mk, homEquiv_symm_universal]

/-- The identity of the representing algebra corresponds to the universal relative pseudocharacter
with the projection `η`. -/
@[simp]
theorem projectedHomEquiv_id :
    projectedHomEquiv (AlgHom.id O (ProjectedUniversalAlgebra (r := r) hp η)) =
      ⟨projectedUniversal hp η, hasProjection_projectedUniversal hp η⟩ :=
  Subtype.ext <| by rw [coe_projectedHomEquiv, map_id]

/-- The representing bijection is natural in the coefficient algebra. -/
@[simp]
theorem projectedHomEquiv_comp (φ : A →ₐ[O] B)
    (ψ : ProjectedUniversalAlgebra (r := r) hp η →ₐ[O] A) :
    projectedHomEquiv (φ.comp ψ) =
      ⟨(projectedHomEquiv ψ).val.map φ, (projectedHomEquiv ψ).property.map φ⟩ :=
  Subtype.ext <| by simp only [coe_projectedHomEquiv, map_map]

/-- The inverse of the representing bijection is natural in the coefficient algebra. -/
@[simp]
theorem projectedHomEquiv_symm_map (φ : A →ₐ[O] B)
    (Θ : {Θ : RelativePseudocharacter r Γ A // Θ.HasProjection hp η}) :
    projectedHomEquiv.symm ⟨Θ.val.map φ, Θ.property.map φ⟩ =
      φ.comp (projectedHomEquiv.symm Θ) := by
  rw [Equiv.symm_apply_eq, projectedHomEquiv_comp, Subtype.mk.injEq, Equiv.apply_symm_apply]

/-- The representing bijection is natural in `Γ`. -/
theorem projectedHomEquiv_comp_map {η' : Γ' →* Q} (g : Γ →* Γ') (hg : η'.comp g = η)
    (ψ : ProjectedUniversalAlgebra (r := r) hp η' →ₐ[O] A) :
    projectedHomEquiv (ψ.comp (ProjectedUniversalAlgebra.map hp g hg)) =
      ⟨(projectedHomEquiv ψ).val.comap g, hg ▸ (projectedHomEquiv ψ).property.comap g⟩ :=
  Subtype.ext <| ext_apply fun n f γ ↦ by simp

/-- The homomorphism that `g` induces corresponds to the restriction along `g` of the universal
relative pseudocharacter with the projection `η'`. -/
@[simp]
theorem projectedHomEquiv_projectedUniversalAlgebraMap {η' : Γ' →* Q} (g : Γ →* Γ')
    (hg : η'.comp g = η) :
    projectedHomEquiv (ProjectedUniversalAlgebra.map (r := r) hp g hg) =
      ⟨(projectedUniversal hp η').comap g,
        hg ▸ (hasProjection_projectedUniversal hp η').comap g⟩ :=
  Subtype.ext <| ext_apply fun n f γ ↦ by simp

/-- The inverse of the representing bijection is natural in `Γ`. -/
@[simp]
theorem projectedHomEquiv_symm_comap {η' : Γ' →* Q} (g : Γ →* Γ') (hg : η'.comp g = η)
    (Θ : {Θ : RelativePseudocharacter r Γ' A // Θ.HasProjection hp η'}) :
    projectedHomEquiv.symm ⟨Θ.val.comap g, hg ▸ Θ.property.comap g⟩ =
      (projectedHomEquiv.symm Θ).comp (ProjectedUniversalAlgebra.map hp g hg) := by
  rw [Equiv.symm_apply_eq, projectedHomEquiv_comp_map, Subtype.mk.injEq, Equiv.apply_symm_apply]

end HomEquiv

end TauCeti.HopfAlgebra.RelativePseudocharacter
