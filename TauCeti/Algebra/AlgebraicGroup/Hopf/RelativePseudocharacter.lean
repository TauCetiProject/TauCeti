/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Pseudocharacter

/-!
# Pseudocharacters for conjugation by a subgroup, with prescribed finite projection

Let `H` be an affine group over `O` with the coordinate algebra `C`, and let `N → H` be a
homomorphism of affine groups with the map `r : C → O[N]` on coordinate algebras. We define the
pseudocharacters of a group `Γ` that use the algebras `O[Hⁿ]^N` of functions invariant under
simultaneous conjugation by `N`.

The main example is a group `H` with a finite constant quotient `Q = H / H⁰`, and `N = H⁰`. This is
the definition of J. Quast for a generalized reductive group. When `H` is not connected, `O[Hⁿ]^N`
is in general larger than the algebra `O[Hⁿ]^H` of `TauCeti.HopfAlgebra.Pseudocharacter`. For
example, it contains the indicator functions of the components also when `Q` is not commutative.

Let `π : H → Q` be a homomorphism to a finite constant group that is trivial on `N`. For `q ∈ Qⁿ`
the indicator function `e_q` of `π⁻¹(q)` is an idempotent in `O[Hⁿ]^N`. For a homomorphism
`η : Γ → Q`, a pseudocharacter `Θ` has the projection `η` when `Θₙ(e_q)(γ)` is `1` for `η(γ) = q`
and `0` otherwise. A homomorphism `ρ : Γ → H(A)` has a pseudocharacter with the projection `η`
exactly when `π ∘ ρ = η`.

No reductivity, smoothness or surjectivity is necessary for these statements.

## Main declarations

* `TauCeti.HopfAlgebra.RelativePseudocharacter`: pseudocharacters for conjugation by `N`.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.ofHom`: the pseudocharacter of a homomorphism.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.equivPseudocharacter`: for `N ≃ H` these are the
  pseudocharacters with values in `H`.
* `TauCeti.HopfAlgebra.componentIdempotent`: the idempotent `e_q`.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.HasProjection`: the condition on the projection.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.hasProjection_ofHom_iff`: the pseudocharacter of `ρ`
  has the projection `η` exactly when `π ∘ ρ = η`.

## References

* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Definitions 2.3 and 3.1.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.3](https://arxiv.org/abs/2102.13459)
-/

public section

noncomputable section

open Function PiTensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v w

section Relative

variable {O : Type u} {C : Type v} {N : Type w} [CommSemiring O] [CommSemiring C] [HopfAlgebra O C]
  [CommSemiring N] [HopfAlgebra O N] {n : ℕ}

/-- For a homomorphism `N → H` of affine groups with the map `r` on coordinate algebras, a relative
pseudocharacter of `Γ` with coefficients in `A` is a family of algebra maps
`O[Hⁿ]^N → Map(Γⁿ, A)` for all `n`, compatible with the reindexing of coordinates and with the
multiplication of the last two coordinates. For `N = H⁰` it is an `H`-pseudocharacter in the sense
of Quast. -/
@[ext]
structure RelativePseudocharacter (r : C →ₐc[O] N) (Γ A : Type*) [Mul Γ] [Semiring A]
    [Algebra O A] where
  /-- The function on `Γⁿ` of an `N`-invariant function on `Hⁿ`. -/
  toAlgHom (n : ℕ) : tupleInvariantsAlong r (Fin n) →ₐ[O] ((Fin n → Γ) → A)
  /-- Compatibility with the reindexing of coordinates. -/
  toAlgHom_reindexInvariantsAlong {m n : ℕ} (ζ : Fin m → Fin n)
    (f : tupleInvariantsAlong r (Fin m)) (γ : Fin n → Γ) :
    toAlgHom n (reindexInvariantsAlong ζ f) γ = toAlgHom m f (γ ∘ ζ)
  /-- Compatibility with the multiplication of the last two coordinates. -/
  toAlgHom_mergeInvariantsAlong {n : ℕ} (f : tupleInvariantsAlong r (Fin (n + 1)))
    (γ : Fin (n + 2) → Γ) :
    toAlgHom (n + 2) (mergeInvariantsAlong f) γ =
      toAlgHom (n + 1) f (Fin.contractNth (Fin.last n).castSucc (· * ·) γ)

namespace RelativePseudocharacter

attribute [simp] toAlgHom_reindexInvariantsAlong toAlgHom_mergeInvariantsAlong

variable {r : C →ₐc[O] N} {Γ Γ' Γ'' : Type*}

section Semiring

variable {A B D : Type*} [Semiring A] [Algebra O A] [Semiring B] [Algebra O B] [Semiring D]
  [Algebra O D]

section Mul

variable [Mul Γ]

/-- Two relative pseudocharacters are equal when all their values are equal. -/
theorem ext_apply {Θ Θ' : RelativePseudocharacter r Γ A}
    (h : ∀ n (f : tupleInvariantsAlong r (Fin n)) (γ : Fin n → Γ),
      Θ.toAlgHom n f γ = Θ'.toAlgHom n f γ) :
    Θ = Θ' :=
  RelativePseudocharacter.ext (funext fun n ↦ AlgHom.ext fun f ↦ funext (h n f))

/-- Change of the coefficients of a relative pseudocharacter. -/
def map (φ : A →ₐ[O] B) (Θ : RelativePseudocharacter r Γ A) : RelativePseudocharacter r Γ B where
  toAlgHom n := (φ.compLeft (Fin n → Γ)).comp (Θ.toAlgHom n)
  toAlgHom_reindexInvariantsAlong ζ f γ := by simp
  toAlgHom_mergeInvariantsAlong f γ := by simp

@[simp]
theorem map_apply (φ : A →ₐ[O] B) (Θ : RelativePseudocharacter r Γ A)
    (f : tupleInvariantsAlong r (Fin n)) (γ : Fin n → Γ) :
    (Θ.map φ).toAlgHom n f γ = φ (Θ.toAlgHom n f γ) :=
  (rfl)

@[simp]
theorem map_id (Θ : RelativePseudocharacter r Γ A) : Θ.map (AlgHom.id O A) = Θ :=
  ext_apply fun _ f γ ↦ by simp

@[simp]
theorem map_map (ψ : B →ₐ[O] D) (φ : A →ₐ[O] B) (Θ : RelativePseudocharacter r Γ A) :
    (Θ.map φ).map ψ = Θ.map (ψ.comp φ) :=
  ext_apply fun _ f γ ↦ by simp

/-- The restriction of a relative pseudocharacter to the functions that are invariant under
conjugation by all of `H`. -/
def toPseudocharacter (Θ : RelativePseudocharacter r Γ A) : Pseudocharacter O C Γ A where
  toAlgHom n := (Θ.toAlgHom n).comp
    (Subalgebra.inclusion (tupleInvariants_le_tupleInvariantsAlong r))
  toAlgHom_reindexInvariants ζ f γ := by
    have h : Subalgebra.inclusion (tupleInvariants_le_tupleInvariantsAlong r)
        (reindexInvariants ζ f) = reindexInvariantsAlong ζ (Subalgebra.inclusion
          (tupleInvariants_le_tupleInvariantsAlong r) f) :=
      Subtype.ext <| by
        rw [Subalgebra.coe_inclusion, coe_reindexInvariants, coe_reindexInvariantsAlong,
          Subalgebra.coe_inclusion]
    rw [AlgHom.comp_apply, h, Θ.toAlgHom_reindexInvariantsAlong, AlgHom.comp_apply]
  toAlgHom_mergeInvariants f γ := by
    have h : Subalgebra.inclusion (tupleInvariants_le_tupleInvariantsAlong r)
        (mergeInvariants f) = mergeInvariantsAlong (Subalgebra.inclusion
          (tupleInvariants_le_tupleInvariantsAlong r) f) :=
      Subtype.ext <| by
        rw [Subalgebra.coe_inclusion, coe_mergeInvariants, coe_mergeInvariantsAlong,
          Subalgebra.coe_inclusion]
    rw [AlgHom.comp_apply, h, Θ.toAlgHom_mergeInvariantsAlong, AlgHom.comp_apply]

@[simp]
theorem toPseudocharacter_apply (Θ : RelativePseudocharacter r Γ A)
    (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    Θ.toPseudocharacter.toAlgHom n f γ =
      Θ.toAlgHom n (Subalgebra.inclusion (tupleInvariants_le_tupleInvariantsAlong r) f) γ :=
  (rfl)

/-- For an isomorphism `N ≃ H`, for example for `N = H⁰` and connected `H`, the relative
pseudocharacters are the pseudocharacters with values in `H`. -/
def equivPseudocharacter (hr : Bijective r) :
    RelativePseudocharacter r Γ A ≃ Pseudocharacter O C Γ A where
  toFun := toPseudocharacter
  invFun Θ :=
    { toAlgHom := fun n ↦ (Θ.toAlgHom n).comp
        (Subalgebra.inclusion (tupleInvariantsAlong_eq_of_bijective hr).le)
      toAlgHom_reindexInvariantsAlong := fun ζ f γ ↦ by
        have h : Subalgebra.inclusion (tupleInvariantsAlong_eq_of_bijective hr).le
            (reindexInvariantsAlong ζ f) = reindexInvariants ζ (Subalgebra.inclusion
              (tupleInvariantsAlong_eq_of_bijective hr).le f) :=
          Subtype.ext <| by
            rw [Subalgebra.coe_inclusion, coe_reindexInvariants, coe_reindexInvariantsAlong,
              Subalgebra.coe_inclusion]
        rw [AlgHom.comp_apply, h, Θ.toAlgHom_reindexInvariants, AlgHom.comp_apply]
      toAlgHom_mergeInvariantsAlong := fun f γ ↦ by
        have h : Subalgebra.inclusion (tupleInvariantsAlong_eq_of_bijective hr).le
            (mergeInvariantsAlong f) = mergeInvariants (Subalgebra.inclusion
              (tupleInvariantsAlong_eq_of_bijective hr).le f) :=
          Subtype.ext <| by
            rw [Subalgebra.coe_inclusion, coe_mergeInvariants, coe_mergeInvariantsAlong,
              Subalgebra.coe_inclusion]
        rw [AlgHom.comp_apply, h, Θ.toAlgHom_mergeInvariants, AlgHom.comp_apply] }
  left_inv Θ := ext_apply fun _ f γ ↦ by simp
  right_inv Θ := Pseudocharacter.ext_apply fun _ f γ ↦ by simp

@[simp]
theorem equivPseudocharacter_apply (hr : Bijective r) (Θ : RelativePseudocharacter r Γ A) :
    equivPseudocharacter hr Θ = Θ.toPseudocharacter :=
  (rfl)

@[simp]
theorem equivPseudocharacter_symm_apply (hr : Bijective r) (Θ : Pseudocharacter O C Γ A)
    (f : tupleInvariantsAlong r (Fin n)) (γ : Fin n → Γ) :
    ((equivPseudocharacter hr).symm Θ).toAlgHom n f γ =
      Θ.toAlgHom n (Subalgebra.inclusion (tupleInvariantsAlong_eq_of_bijective hr).le f) γ :=
  (rfl)

end Mul

variable [MulOne Γ] [MulOne Γ'] [MulOne Γ'']

/-- Restriction of a relative pseudocharacter along a homomorphism `Γ' → Γ`. -/
def comap (h : Γ' →* Γ) (Θ : RelativePseudocharacter r Γ A) : RelativePseudocharacter r Γ' A where
  toAlgHom n := (TauCeti.AlgHom.funLeft O (fun _ : Fin n → Γ ↦ A)
    (fun γ : Fin n → Γ' ↦ h ∘ γ)).comp (Θ.toAlgHom n)
  toAlgHom_reindexInvariantsAlong ζ f γ := by simp [Function.comp_assoc]
  toAlgHom_mergeInvariantsAlong f γ := by
    simp [Fin.comp_contractNth (· * ·) (· * ·) (map_mul h)]

@[simp]
theorem comap_apply (h : Γ' →* Γ) (Θ : RelativePseudocharacter r Γ A)
    (f : tupleInvariantsAlong r (Fin n)) (γ : Fin n → Γ') :
    (Θ.comap h).toAlgHom n f γ = Θ.toAlgHom n f (h ∘ γ) := by
  simp [comap]

@[simp]
theorem comap_id (Θ : RelativePseudocharacter r Γ A) : Θ.comap (MonoidHom.id Γ) = Θ :=
  ext_apply fun _ f γ ↦ by simp

@[simp]
theorem comap_comap (h' : Γ'' →* Γ') (h : Γ' →* Γ) (Θ : RelativePseudocharacter r Γ A) :
    (Θ.comap h).comap h' = Θ.comap (h.comp h') :=
  ext_apply fun _ f γ ↦ by simp [Function.comp_assoc]

/-- Restriction commutes with the change of coefficients. -/
theorem map_comap (φ : A →ₐ[O] B) (h : Γ' →* Γ) (Θ : RelativePseudocharacter r Γ A) :
    (Θ.comap h).map φ = (Θ.map φ).comap h :=
  ext_apply fun _ f γ ↦ by simp

end Semiring

section CommSemiring

variable [MulOne Γ] [MulOne Γ']

variable {A B : Type*} [CommSemiring A] [Algebra O A] [CommSemiring B] [Algebra O B]

variable (r) in
/-- The relative pseudocharacter `Θₙ(f)(γ) = f(ρ(γ))` of a homomorphism `ρ` into the points of
`H`. -/
def ofHom (ρ : Γ →* WithConv (C →ₐ[O] A)) : RelativePseudocharacter r Γ A where
  toAlgHom n := AlgHom.pi fun γ ↦ (tupleEval (ρ ∘ γ)).comp (tupleInvariantsAlong r (Fin n)).val
  toAlgHom_reindexInvariantsAlong ζ f γ := by simp [Function.comp_assoc]
  toAlgHom_mergeInvariantsAlong f γ := by
    simp [Fin.comp_contractNth (· * ·) (· * ·) (map_mul ρ)]

@[simp]
theorem ofHom_apply (ρ : Γ →* WithConv (C →ₐ[O] A)) (f : tupleInvariantsAlong r (Fin n))
    (γ : Fin n → Γ) : (ofHom r ρ).toAlgHom n f γ = tupleEval (ρ ∘ γ) f.val :=
  (rfl)

/-- Homomorphisms that are conjugate by a point of `N` have the same relative pseudocharacter. -/
theorem ofHom_conj (ρ : Γ →* WithConv (C →ₐ[O] A)) (g : WithConv (N →ₐ[O] A)) :
    ofHom r ((MulAut.conj (BialgHom.mapDomain r g) :
      WithConv (C →ₐ[O] A) →* WithConv (C →ₐ[O] A)).comp ρ) = ofHom r ρ :=
  ext_apply fun _ f γ ↦ by
    simpa [Function.comp_def] using tupleEval_conj_mapDomain f.property g (ρ ∘ γ)

/-- Change of coefficients of the relative pseudocharacter of a homomorphism. -/
@[simp]
theorem map_ofHom (φ : A →ₐ[O] B) (ρ : Γ →* WithConv (C →ₐ[O] A)) :
    (ofHom r ρ).map φ = ofHom r ((AlgHom.mapValue φ).comp ρ) :=
  ext_apply fun _ f γ ↦ by
    simpa [Function.comp_def] using map_tupleEval φ (ρ ∘ γ) f.val

/-- Restriction of the relative pseudocharacter of a homomorphism. -/
@[simp]
theorem comap_ofHom (h : Γ' →* Γ) (ρ : Γ →* WithConv (C →ₐ[O] A)) :
    (ofHom r ρ).comap h = ofHom r (ρ.comp h) :=
  ext_apply fun _ f γ ↦ by simp [Function.comp_assoc]

/-- On the functions that are invariant under all of `H`, the relative pseudocharacter of a
homomorphism is its pseudocharacter. -/
@[simp]
theorem toPseudocharacter_ofHom (ρ : Γ →* WithConv (C →ₐ[O] A)) :
    (ofHom r ρ).toPseudocharacter = Pseudocharacter.ofHom ρ :=
  Pseudocharacter.ext_apply fun _ f γ ↦ by simp

end CommSemiring

end RelativePseudocharacter

end Relative

section Projection

variable {O : Type u} {C : Type v} {N : Type w} [CommRing O] [CommSemiring C] [HopfAlgebra O C]
  [CommSemiring N] [HopfAlgebra O N] {Q : Type*} [Group Q] [Finite Q]
  {r : C →ₐc[O] N} {p : ConstantGroup.coordinateRing O Q →ₐc[O] C}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*} [CommSemiring S] [Algebra O S]

/-- When the composite `N → H → Q` is trivial, a point of `N` has the trivial image in `Q`. -/
theorem mapDomain_mapDomain_eq_one
    (hp : ∀ x, r (p x) = algebraMap O N (Coalgebra.counit x)) (g : WithConv (N →ₐ[O] S)) :
    BialgHom.mapDomain p (BialgHom.mapDomain r g) = 1 :=
  WithConv.ofConv_injective <| AlgHom.ext fun x ↦ by simp [hp]

/-- The component idempotent `e_q` of a tuple `q` in the finite group `Q`: the indicator function
of the preimage of `q` under `H^ι → Q^ι`. Here `p` is the map of the projection `H → Q` on
coordinate algebras. By the hypothesis `hp` the projection is trivial on `N`, so `e_q` is invariant
under conjugation by `N`. -/
def componentIdempotent (hp : ∀ x, r (p x) = algebraMap O N (Coalgebra.counit x)) (q : ι → Q) :
    tupleInvariantsAlong r ι :=
  ⟨tprod O fun i ↦ p (ConstantGroup.delta O Q (q i)),
    mem_tupleInvariantsAlong_iff.mpr fun S _ _ g x ↦ by
      have h (i : ι) : BialgHom.mapDomain p
          (BialgHom.mapDomain r g * x i * (BialgHom.mapDomain r g)⁻¹) =
            BialgHom.mapDomain p (x i) := by
        have hinv : BialgHom.mapDomain p (BialgHom.mapDomain r g)⁻¹ = 1 := by
          rw [← map_inv, mapDomain_mapDomain_eq_one hp]
        rw [map_mul, map_mul, mapDomain_mapDomain_eq_one hp, hinv, one_mul, mul_one]
      rw [tupleEval_tprod, tupleEval_tprod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simpa using congrArg (fun y ↦ y.ofConv (ConstantGroup.delta O Q (q i))) (h i)⟩

variable (hp : ∀ x, r (p x) = algebraMap O N (Coalgebra.counit x))

theorem coe_componentIdempotent (q : ι → Q) :
    (componentIdempotent hp q : ⨂[O] _ : ι, C) =
      tprod O fun i ↦ p (ConstantGroup.delta O Q (q i)) :=
  (rfl)

/-- The value of a component idempotent at a tuple of points. -/
@[simp]
theorem tupleEval_componentIdempotent (q : ι → Q) (x : ι → WithConv (C →ₐ[O] S)) :
    tupleEval x (componentIdempotent hp q : ⨂[O] _ : ι, C) =
      ∏ i, (x i).ofConv (p (ConstantGroup.delta O Q (q i))) := by
  rw [coe_componentIdempotent, tupleEval_tprod]

/-- The functions `e_q` for all tuples `q` are complete orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_componentIdempotent [Fintype Q] :
    CompleteOrthogonalIdempotents
      (componentIdempotent hp : (ι → Q) → tupleInvariantsAlong r ι) := by
  have hδ := ConstantGroup.completeOrthogonalIdempotents_map_delta O Q
    (p : ConstantGroup.coordinateRing O Q →+* C)
  refine ⟨⟨fun q ↦ Subtype.ext ?_, fun q q' hq ↦ Subtype.ext ?_⟩, Subtype.ext ?_⟩
  · rw [Subalgebra.coe_mul, coe_componentIdempotent, tprod_mul_tprod]
    exact congrArg (tprod O) (funext fun i ↦ hδ.idem (q i))
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
    simp only [Subalgebra.coe_mul, coe_componentIdempotent, tprod_mul_tprod,
      Subalgebra.coe_zero]
    exact (tprod O).map_coord_zero i (hδ.ortho hi)
  · simp only [← Subalgebra.val_apply, map_sum, map_one]
    simp only [Subalgebra.val_apply, coe_componentIdempotent]
    rw [← MultilinearMap.map_sum (tprod O) fun (_ : ι) j ↦ p (ConstantGroup.delta O Q j)]
    exact congrArg (tprod O) (funext fun _ ↦ hδ.complete)

/-- A component idempotent is the product of the idempotents of its entries. -/
theorem componentIdempotent_eq_prod {n : ℕ} (q : Fin n → Q) :
    componentIdempotent hp q =
      ∏ i, reindexInvariantsAlong (fun _ : Fin 1 ↦ i) (componentIdempotent hp fun _ ↦ q i) := by
  have key (f : ⨂[O] _ : Fin n, C) : tupleEval (univTuple O C (Fin n)) f = f := by
    rw [tupleEval_univTuple, AlgHom.id_apply]
  refine Subtype.ext ((key _).symm.trans (Eq.trans ?_ (key _)))
  rw [tupleEval_componentIdempotent, ← Subalgebra.val_apply, map_prod, map_prod]
  simp only [Subalgebra.val_apply, tupleEval_reindexInvariantsAlong,
    tupleEval_componentIdempotent, Fin.prod_univ_one, Function.comp_apply]

namespace RelativePseudocharacter

variable {Γ Γ' A B : Type*} [MulOne Γ] [MulOne Γ'] [CommSemiring A] [Algebra O A] [CommSemiring B]
  [Algebra O B] [DecidableEq Q]

/-- The relative pseudocharacter `Θ` has the projection `η : Γ → Q` when `Θₙ(e_q)(γ)` is `1` for
`η(γ) = q` and `0` otherwise. -/
def HasProjection (Θ : RelativePseudocharacter r Γ A) (η : Γ →* Q) : Prop :=
  ∀ (n : ℕ) (q : Fin n → Q) (γ : Fin n → Γ),
    Θ.toAlgHom n (componentIdempotent hp q) γ = if η ∘ γ = q then 1 else 0

variable {hp} {Θ : RelativePseudocharacter r Γ A} {η η' : Γ →* Q}

theorem HasProjection.toAlgHom_componentIdempotent (h : Θ.HasProjection hp η) {n : ℕ}
    (q : Fin n → Q) (γ : Fin n → Γ) :
    Θ.toAlgHom n (componentIdempotent hp q) γ = if η ∘ γ = q then 1 else 0 :=
  h n q γ

/-- The projection is determined by the idempotents in one variable: it is sufficient that
`Θ₁(e_{η(γ)})(γ) = 1` for each `γ`. -/
theorem hasProjection_iff : Θ.HasProjection hp η ↔
    ∀ γ : Γ, Θ.toAlgHom 1 (componentIdempotent hp fun _ ↦ η γ) (fun _ ↦ γ) = 1 := by
  refine ⟨fun h γ ↦ (h 1 _ _).trans (ite_eq_left rfl), fun h n q γ ↦ ?_⟩
  have hone (g : Γ) (a : Q) :
      Θ.toAlgHom 1 (componentIdempotent hp fun _ ↦ a) (fun _ ↦ g) = if η g = a then 1 else 0 := by
    split_ifs with ha
    · exact ha ▸ h g
    · have := Fintype.ofFinite Q
      have hortho := (completeOrthogonalIdempotents_componentIdempotent (ι := Fin 1) hp).ortho
        (i := fun _ ↦ a) (j := fun _ ↦ η g) fun hq ↦ ha (congrFun hq 0).symm
      simpa [h g] using congrArg (fun f ↦ Θ.toAlgHom 1 f fun _ ↦ g) hortho
  rw [componentIdempotent_eq_prod, map_prod, Finset.prod_apply]
  simp only [toAlgHom_reindexInvariantsAlong, Function.comp_def, hone, Finset.prod_ite_zero,
    Finset.prod_const_one, Finset.mem_univ, true_implies, funext_iff]

/-- Over a nontrivial algebra a relative pseudocharacter has at most one projection. -/
theorem HasProjection.unique [Nontrivial A] (h : Θ.HasProjection hp η)
    (h' : Θ.HasProjection hp η') : η = η' := by
  ext γ
  by_contra hne
  have h₀ := (h' 1 (fun _ ↦ η γ) fun _ ↦ γ).trans
    (ite_eq_right fun hq ↦ hne (congrFun hq 0).symm)
  exact one_ne_zero ((hasProjection_iff.mp h γ).symm.trans h₀)

/-- Change of coefficients preserves the projection. -/
theorem HasProjection.map (h : Θ.HasProjection hp η) (φ : A →ₐ[O] B) :
    (Θ.map φ).HasProjection hp η :=
  hasProjection_iff.mpr fun γ ↦ by rw [map_apply, hasProjection_iff.mp h γ, map_one]

/-- Restriction along `f : Γ' → Γ` changes the projection `η` to `η ∘ f`. -/
theorem HasProjection.comap (h : Θ.HasProjection hp η) (f : Γ' →* Γ) :
    (Θ.comap f).HasProjection hp (η.comp f) :=
  hasProjection_iff.mpr fun γ ↦ (comap_apply _ _ _ _).trans (hasProjection_iff.mp h (f γ))

/-- When `Q` is trivial, for example for connected `H` and `Q = H / H⁰`, the condition on the
projection is always true. -/
theorem hasProjection_of_subsingleton [Subsingleton Q] (Θ : RelativePseudocharacter r Γ A)
    (η : Γ →* Q) : Θ.HasProjection hp η :=
  hasProjection_iff.mpr fun γ ↦ by
    have := Fintype.ofFinite Q
    have hsum := (completeOrthogonalIdempotents_componentIdempotent (ι := Fin 1) hp).complete
    rw [Fintype.sum_subsingleton _ fun _ ↦ η γ] at hsum
    rw [hsum, map_one, Pi.one_apply]

/-- **The projection of a homomorphism.** The relative pseudocharacter of `ρ : Γ → H(A)` has the
projection `η` exactly when the composite of `ρ` with `H(A) → Q(A)` is the constant point `η`. -/
theorem hasProjection_ofHom_iff {ρ : Γ →* WithConv (C →ₐ[O] A)} :
    (ofHom r ρ).HasProjection hp η ↔
      (BialgHom.mapDomain p).comp ρ =
        ((AlgHom.mapValue (Algebra.ofId O A)).comp (ConstantGroup.toPoints O Q)).comp η := by
  refine ⟨fun h ↦ MonoidHom.ext fun γ ↦ WithConv.ofConv_injective <| AlgHom.ext fun x ↦ ?_,
    fun h ↦ hasProjection_iff.mpr fun γ ↦ ?_⟩
  · have := Fintype.ofFinite Q
    have hδ (a : Q) :
        (ρ γ).ofConv (p (ConstantGroup.delta O Q a)) = if η γ = a then 1 else 0 := by
      simpa [funext_iff] using h 1 (fun _ ↦ a) fun _ ↦ γ
    conv_lhs => rw [ConstantGroup.eq_sum_smul_delta O Q x]
    simp [hδ, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  · have hγ := congrArg (fun y ↦ y.ofConv (ConstantGroup.delta O Q (η γ))) (DFunLike.congr_fun h γ)
    simpa using hγ

end RelativePseudocharacter

end Projection

end TauCeti.HopfAlgebra
