/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Algebra.Pi
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.Group.Fin.Tuple
public import TauCeti.RingTheory.PiTensorProduct.FiberwiseMul

/-!
# Pseudocharacters with values in an affine group

Let `C` be a commutative Hopf algebra over a commutative semiring `O`. It represents an affine group
`H`, and the points of `H` over a commutative `O`-algebra `S` are the algebra maps `C → S` with the
convolution product. The tensor power `⨂ⁿ C` is the coordinate algebra of `Hⁿ`.

This file defines the algebra `O[Hⁿ]^H` of functions on `Hⁿ` that are invariant under simultaneous
conjugation by `H`. The invariance is an equation over the universal tuple, so it holds for the
points over each coefficient algebra, also a nonreduced one. A reindexing of the coordinates and
the multiplication of the last two coordinates give maps between these algebras.

An `H`-*pseudocharacter* of `Γ` with values in `A` is a family of algebra maps
`Θₙ : O[Hⁿ]^H → Map(Γⁿ, A)` that is compatible with these two operations. This is the algebraic part
of the definition of V. Lafforgue: `Θₙ(f)` is an arbitrary function on `Γⁿ`. For a topological
group `Γ` the continuity of these functions is a separate condition, which is not imposed here. The
setting of an arbitrary base ring `O`, with the evaluation at a homomorphism, is that of J. Quast.

A homomorphism `ρ : Γ → H(A)` gives the pseudocharacter `Θₙ(f)(γ) = f(ρ(γ))`, and
conjugate homomorphisms give the same one. The algebra `⨂⁰ C` is `O`, so `Θ₀` is the coefficient map
and contains no data.

## Main declarations

* `TauCeti.HopfAlgebra.tupleEval`: evaluation of a function on `Hⁿ` at a tuple of points.
* `TauCeti.HopfAlgebra.tupleInvariants`: the algebra `O[Hⁿ]^H`.
* `TauCeti.HopfAlgebra.mem_tupleInvariants_iff`: invariance over each coefficient algebra.
* `TauCeti.HopfAlgebra.reindexInvariants`, `TauCeti.HopfAlgebra.mergeInvariants`: the two pullbacks.
* `TauCeti.HopfAlgebra.Pseudocharacter`: pseudocharacters with values in an affine group.
* `TauCeti.HopfAlgebra.Pseudocharacter.ofHom`: the pseudocharacter of a homomorphism.
* `TauCeti.HopfAlgebra.Pseudocharacter.map`, `TauCeti.HopfAlgebra.Pseudocharacter.comap`: change of
  the coefficients and of the group.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 11.
* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Definition 3.1 and the evaluation at a representation after it.
* G. Böckle, M. Harris, C. Khare, J. A. Thorne, *`Ĝ`-local systems on smooth projective curves are
  potentially automorphic*, Acta Math. 223 (2019), Definition 4.1 and Lemma 4.3.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.3.7](https://arxiv.org/abs/2102.13459)
-/

public section

noncomputable section

open Function PiTensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v

variable {O : Type u} {C : Type v} [CommSemiring O] {S T : Type*} [CommSemiring S] [Algebra O S]
  [CommSemiring T] [Algebra O T] {l m n : ℕ}

section Evaluation

section Semiring

variable [Semiring C] [Algebra O C]

/-- Evaluation of a function on `Hⁿ` at a tuple of `n` points of the affine group `H`. -/
def tupleEval (x : Fin n → WithConv (C →ₐ[O] S)) : (⨂[O] _ : Fin n, C) →ₐ[O] S :=
  productMap fun i ↦ (x i).ofConv

@[simp]
theorem tupleEval_tprod (x : Fin n → WithConv (C →ₐ[O] S)) (c : Fin n → C) :
    tupleEval x (tprod O c) = ∏ i, (x i).ofConv (c i) :=
  productMap_tprod _ _

/-- The evaluation at a tuple restricts to the point `x i` on the factor `i`. -/
@[simp]
theorem tupleEval_comp_singleAlgHom (x : Fin n → WithConv (C →ₐ[O] S)) (i : Fin n) :
    (tupleEval x).comp (singleAlgHom (R := O) (A := fun _ : Fin n ↦ C) i) = (x i).ofConv :=
  productMap_comp_singleAlgHom _ _

-- `simp↓` applies this lemma before `singleAlgHom` unfolds to a pure tensor.
@[simp↓]
theorem tupleEval_singleAlgHom (x : Fin n → WithConv (C →ₐ[O] S)) (i : Fin n) (c : C) :
    tupleEval x (singleAlgHom (R := O) (A := fun _ : Fin n ↦ C) i c) = (x i).ofConv c :=
  AlgHom.congr_fun (tupleEval_comp_singleAlgHom x i) c

variable (O C n) in
/-- The universal `n`-tuple of points of `H`, with values in the coordinate algebra of `Hⁿ`. -/
def univTuple (i : Fin n) : WithConv (C →ₐ[O] ⨂[O] _ : Fin n, C) :=
  toConv (singleAlgHom (R := O) (A := fun _ : Fin n ↦ C) i)

/-- The algebra map of the universal point `i` is the inclusion of the factor `i`. -/
theorem univTuple_ofConv (i : Fin n) :
    (univTuple O C n i).ofConv = singleAlgHom (R := O) (A := fun _ : Fin n ↦ C) i :=
  (rfl)

/-- The value of the universal tuple at a tuple is this tuple, for the algebra maps. -/
@[simp]
theorem tupleEval_comp_univTuple (x : Fin n → WithConv (C →ₐ[O] S)) (i : Fin n) :
    (tupleEval x).comp (univTuple O C n i).ofConv = (x i).ofConv := by
  rw [univTuple_ofConv, tupleEval_comp_singleAlgHom]

end Semiring

section Bialgebra

variable [Semiring C] [Bialgebra O C]

/-- A map of coefficient algebras takes the value at a tuple to the value at the image tuple. -/
theorem comp_tupleEval (φ : S →ₐ[O] T) (x : Fin n → WithConv (C →ₐ[O] S)) :
    φ.comp (tupleEval x) = tupleEval fun i ↦ AlgHom.mapValue φ (x i) := by
  simp only [tupleEval, comp_productMap, AlgHom.mapValue_apply, WithConv.ofConv_toConv]

theorem map_tupleEval (φ : S →ₐ[O] T) (x : Fin n → WithConv (C →ₐ[O] S)) (f : ⨂[O] _ : Fin n, C) :
    φ (tupleEval x f) = tupleEval (fun i ↦ AlgHom.mapValue φ (x i)) f :=
  AlgHom.congr_fun (comp_tupleEval φ x) f

end Bialgebra

section CommSemiring

variable [CommSemiring C] [Algebra O C]

/-- Evaluation at the universal tuple is the identity. -/
@[simp]
theorem tupleEval_univTuple : tupleEval (univTuple O C n) = AlgHom.id O _ := by
  rw [← fiberwiseMul_id O fun _ : Fin n ↦ C, fiberwiseMul_def]
  simp only [tupleEval, univTuple, WithConv.ofConv_toConv, id_eq]

/-- The value of a function with the coordinates `ζ` is the value at the tuple `x ∘ ζ`. -/
@[simp]
theorem tupleEval_fiberwiseMul (ζ : Fin m → Fin n) (x : Fin n → WithConv (C →ₐ[O] S))
    (f : ⨂[O] _ : Fin m, C) :
    tupleEval x (fiberwiseMul (A := fun _ : Fin n ↦ C) ζ f) = tupleEval (x ∘ ζ) f := by
  simp only [fiberwiseMul_def, ← AlgHom.comp_apply, tupleEval, comp_productMap,
    productMap_comp_singleAlgHom, comp_apply]

end CommSemiring

/-- Each tuple is the image of the universal tuple. The `simp` form is
`TauCeti.HopfAlgebra.tupleEval_comp_univTuple`. -/
theorem mapValue_tupleEval_univTuple [CommSemiring C] [Bialgebra O C]
    (x : Fin n → WithConv (C →ₐ[O] S)) (i : Fin n) :
    AlgHom.mapValue (tupleEval x) (univTuple O C n i) = x i := by
  simp

end Evaluation

variable [CommSemiring C] [HopfAlgebra O C]

section Invariants

variable (O C n) in
/-- The algebra `O[Hⁿ]^H` of the functions on `Hⁿ` that are invariant under simultaneous conjugation
by `H`: the conjugate of the universal tuple by the universal point has the same value as the
universal tuple. -/
def tupleInvariants : Subalgebra O (⨂[O] _ : Fin n, C) :=
  AlgHom.equalizer
    (tupleEval fun i ↦
      toConv (Algebra.TensorProduct.includeRight : C →ₐ[O] (⨂[O] _ : Fin n, C) ⊗[O] C) *
        AlgHom.mapValue Algebra.TensorProduct.includeLeft (univTuple O C n i) *
          (toConv (Algebra.TensorProduct.includeRight : C →ₐ[O] (⨂[O] _ : Fin n, C) ⊗[O] C))⁻¹)
    Algebra.TensorProduct.includeLeft

/-- The value of an invariant function does not change when the tuple is conjugated by a point. -/
theorem tupleEval_conj {f : ⨂[O] _ : Fin n, C} (hf : f ∈ tupleInvariants O C n)
    (g : WithConv (C →ₐ[O] S)) (x : Fin n → WithConv (C →ₐ[O] S)) :
    tupleEval (fun i ↦ g * x i * g⁻¹) f = tupleEval x f := by
  let φ : (⨂[O] _ : Fin n, C) ⊗[O] C →ₐ[O] S :=
    Algebra.TensorProduct.productMap (tupleEval x) g.ofConv
  have hleft : φ.comp Algebra.TensorProduct.includeLeft = tupleEval x :=
    Algebra.TensorProduct.productMap_left _ _
  have hg : AlgHom.mapValue φ (toConv Algebra.TensorProduct.includeRight) = g := by
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, Algebra.TensorProduct.productMap_right,
      WithConv.toConv_ofConv]
  have hg' : AlgHom.mapValue φ (toConv Algebra.TensorProduct.includeRight)⁻¹ = g⁻¹ :=
    (map_inv _ _).trans (congrArg _ hg)
  have hx (i : Fin n) : AlgHom.mapValue φ
      (AlgHom.mapValue Algebra.TensorProduct.includeLeft (univTuple O C n i)) = x i := by
    rw [AlgHom.mapValue_mapValue, hleft, mapValue_tupleEval_univTuple]
  have h := congrArg φ ((AlgHom.mem_equalizer _ _ _).mp hf)
  rw [map_tupleEval] at h
  simp only [map_mul, hg', hg, hx] at h
  exact h.trans (AlgHom.congr_fun hleft f)

/-- **Invariance over each coefficient algebra.** A function on `Hⁿ` is in `O[Hⁿ]^H` exactly when
its values at tuples over each commutative `O`-algebra do not change under conjugation. -/
theorem mem_tupleInvariants_iff {f : ⨂[O] _ : Fin n, C} :
    f ∈ tupleInvariants O C n ↔
      ∀ (S : Type (max u v)) [CommSemiring S] [Algebra O S] (g : WithConv (C →ₐ[O] S))
        (x : Fin n → WithConv (C →ₐ[O] S)),
        tupleEval (fun i ↦ g * x i * g⁻¹) f = tupleEval x f := by
  refine ⟨fun hf S _ _ g x ↦ tupleEval_conj hf g x, fun h ↦ ?_⟩
  refine (AlgHom.mem_equalizer _ _ _).mpr ((h _ _ _).trans ?_)
  rw [← map_tupleEval, tupleEval_univTuple, AlgHom.id_apply]

/-- The pullback `O[Hᵐ]^H → O[Hⁿ]^H` along the map `Hⁿ → Hᵐ` that selects the coordinates `ζ`. -/
def reindexInvariants (ζ : Fin m → Fin n) : tupleInvariants O C m →ₐ[O] tupleInvariants O C n :=
  ((fiberwiseMul (A := fun _ : Fin n ↦ C) ζ).comp (tupleInvariants O C m).val).codRestrict _
    fun f ↦ mem_tupleInvariants_iff.mpr fun S _ _ g x ↦ by
      simp only [AlgHom.comp_apply, tupleEval_fiberwiseMul]
      exact tupleEval_conj f.property g (x ∘ ζ)

theorem coe_reindexInvariants (ζ : Fin m → Fin n) (f : tupleInvariants O C m) :
    (reindexInvariants ζ f : ⨂[O] _ : Fin n, C) =
      fiberwiseMul (A := fun _ : Fin n ↦ C) ζ f.val := by
  rw [reindexInvariants, AlgHom.coe_codRestrict, AlgHom.comp_apply, Subalgebra.val_apply]

/-- The value of a reindexed function is the value at the reindexed tuple. -/
@[simp]
theorem tupleEval_reindexInvariants (ζ : Fin m → Fin n) (f : tupleInvariants O C m)
    (x : Fin n → WithConv (C →ₐ[O] S)) :
    tupleEval x (reindexInvariants ζ f : ⨂[O] _ : Fin n, C) = tupleEval (x ∘ ζ) f.val := by
  rw [coe_reindexInvariants, tupleEval_fiberwiseMul]

/-- Functions on `Hⁿ` are equal if they have the same value at the universal tuple. -/
private theorem eq_of_tupleEval_univTuple {f f' : ⨂[O] _ : Fin n, C}
    (h : tupleEval (univTuple O C n) f = tupleEval (univTuple O C n) f') : f = f' := by
  simpa using h

@[simp]
theorem reindexInvariants_id :
    reindexInvariants (id : Fin n → Fin n) = AlgHom.id O (tupleInvariants O C n) :=
  AlgHom.ext fun f ↦ Subtype.ext <| eq_of_tupleEval_univTuple <| by
    rw [tupleEval_reindexInvariants, Function.comp_id, AlgHom.id_apply]

theorem reindexInvariants_comp (ζ : Fin m → Fin n) (ξ : Fin l → Fin m) :
    reindexInvariants (O := O) (C := C) (ζ ∘ ξ) =
      (reindexInvariants ζ).comp (reindexInvariants ξ) :=
  AlgHom.ext fun f ↦ Subtype.ext <| eq_of_tupleEval_univTuple <| by
    rw [tupleEval_reindexInvariants, AlgHom.comp_apply, tupleEval_reindexInvariants,
      tupleEval_reindexInvariants, Function.comp_assoc]

@[simp]
theorem reindexInvariants_reindexInvariants (ζ : Fin m → Fin n) (ξ : Fin l → Fin m)
    (f : tupleInvariants O C l) :
    reindexInvariants ζ (reindexInvariants ξ f) = reindexInvariants (ζ ∘ ξ) f :=
  (AlgHom.congr_fun (reindexInvariants_comp ζ ξ) f).symm

/-- The pullback `O[Hⁿ⁺¹]^H → O[Hⁿ⁺²]^H` along the multiplication of the last two coordinates. -/
def mergeInvariants : tupleInvariants O C (n + 1) →ₐ[O] tupleInvariants O C (n + 2) :=
  ((tupleEval (Fin.mergeLast (univTuple O C (n + 2)))).comp
    (tupleInvariants O C (n + 1)).val).codRestrict _ fun f ↦
      mem_tupleInvariants_iff.mpr fun S _ _ g x ↦ by
        simp only [AlgHom.comp_apply, map_tupleEval, Fin.map_mergeLast,
          mapValue_tupleEval_univTuple]
        refine Eq.trans ?_ (tupleEval_conj f.property g (Fin.mergeLast x))
        congr 2
        funext i
        simpa only [MulAut.conj_apply] using (Fin.map_mergeLast (MulAut.conj g) x i).symm

theorem coe_mergeInvariants (f : tupleInvariants O C (n + 1)) :
    (mergeInvariants f : ⨂[O] _ : Fin (n + 2), C) =
      tupleEval (Fin.mergeLast (univTuple O C (n + 2))) f.val := by
  rw [mergeInvariants, AlgHom.coe_codRestrict, AlgHom.comp_apply, Subalgebra.val_apply]

/-- The value of a merged function is the value at the tuple with merged last entries. -/
@[simp]
theorem tupleEval_mergeInvariants (f : tupleInvariants O C (n + 1))
    (x : Fin (n + 2) → WithConv (C →ₐ[O] S)) :
    tupleEval x (mergeInvariants f : ⨂[O] _ : Fin (n + 2), C) =
      tupleEval (Fin.mergeLast x) f.val := by
  rw [coe_mergeInvariants, map_tupleEval]
  simp only [Fin.map_mergeLast, mapValue_tupleEval_univTuple]

end Invariants

variable (O C) in
/-- A pseudocharacter of `Γ` with values in the `A`-points of the affine group `H` that `C`
represents: algebra maps `O[Hⁿ]^H → Map(Γⁿ, A)` for all `n`, compatible with the reindexing of
coordinates and with the multiplication of the last two coordinates. -/
@[ext]
structure Pseudocharacter (Γ A : Type*) [Monoid Γ] [Semiring A] [Algebra O A] where
  /-- The function on `Γⁿ` of an invariant function on `Hⁿ`. -/
  toAlgHom (n : ℕ) : tupleInvariants O C n →ₐ[O] ((Fin n → Γ) → A)
  /-- Compatibility with the reindexing of coordinates. -/
  toAlgHom_reindexInvariants {m n : ℕ} (ζ : Fin m → Fin n) (f : tupleInvariants O C m)
    (γ : Fin n → Γ) : toAlgHom n (reindexInvariants ζ f) γ = toAlgHom m f (γ ∘ ζ)
  /-- Compatibility with the multiplication of the last two coordinates. -/
  toAlgHom_mergeInvariants {n : ℕ} (f : tupleInvariants O C (n + 1)) (γ : Fin (n + 2) → Γ) :
    toAlgHom (n + 2) (mergeInvariants f) γ = toAlgHom (n + 1) f (Fin.mergeLast γ)

namespace Pseudocharacter

attribute [simp] toAlgHom_reindexInvariants toAlgHom_mergeInvariants

variable {Γ Γ' Γ'' : Type*} [Monoid Γ] [Monoid Γ'] [Monoid Γ'']

section Semiring

variable {A B D : Type*} [Semiring A] [Algebra O A] [Semiring B] [Algebra O B] [Semiring D]
  [Algebra O D]

/-- Two pseudocharacters are equal when all their values are equal. -/
theorem ext_apply {Θ Θ' : Pseudocharacter O C Γ A}
    (h : ∀ n (f : tupleInvariants O C n) (γ : Fin n → Γ), Θ.toAlgHom n f γ = Θ'.toAlgHom n f γ) :
    Θ = Θ' :=
  Pseudocharacter.ext (funext fun n ↦ AlgHom.ext fun f ↦ funext (h n f))

/-- Change of the coefficients of a pseudocharacter. -/
def map (φ : A →ₐ[O] B) (Θ : Pseudocharacter O C Γ A) : Pseudocharacter O C Γ B where
  toAlgHom n := (φ.compLeft (Fin n → Γ)).comp (Θ.toAlgHom n)
  toAlgHom_reindexInvariants ζ f γ := by simp
  toAlgHom_mergeInvariants f γ := by simp

@[simp]
theorem map_apply (φ : A →ₐ[O] B) (Θ : Pseudocharacter O C Γ A) (f : tupleInvariants O C n)
    (γ : Fin n → Γ) : (Θ.map φ).toAlgHom n f γ = φ (Θ.toAlgHom n f γ) :=
  (rfl)

@[simp]
theorem map_id (Θ : Pseudocharacter O C Γ A) : Θ.map (AlgHom.id O A) = Θ :=
  ext_apply fun _ f γ ↦ by simp

@[simp]
theorem map_map (ψ : B →ₐ[O] D) (φ : A →ₐ[O] B) (Θ : Pseudocharacter O C Γ A) :
    (Θ.map φ).map ψ = Θ.map (ψ.comp φ) :=
  ext_apply fun _ f γ ↦ by simp

/-- Restriction of a pseudocharacter along a homomorphism `Γ' → Γ`. -/
def comap (h : Γ' →* Γ) (Θ : Pseudocharacter O C Γ A) : Pseudocharacter O C Γ' A where
  toAlgHom n := (TauCeti.AlgHom.funLeft O (fun _ : Fin n → Γ ↦ A)
    (fun γ : Fin n → Γ' ↦ h ∘ γ)).comp (Θ.toAlgHom n)
  toAlgHom_reindexInvariants ζ f γ := by simp [Function.comp_assoc]
  toAlgHom_mergeInvariants f γ := by
    simpa [Function.comp_def] using
      congrArg (Θ.toAlgHom _ f) (funext (Fin.map_mergeLast h γ)).symm

@[simp]
theorem comap_apply (h : Γ' →* Γ) (Θ : Pseudocharacter O C Γ A) (f : tupleInvariants O C n)
    (γ : Fin n → Γ') : (Θ.comap h).toAlgHom n f γ = Θ.toAlgHom n f (h ∘ γ) := by
  simp [comap]

@[simp]
theorem comap_id (Θ : Pseudocharacter O C Γ A) : Θ.comap (MonoidHom.id Γ) = Θ :=
  ext_apply fun _ f γ ↦ by simp

@[simp]
theorem comap_comap (h' : Γ'' →* Γ') (h : Γ' →* Γ) (Θ : Pseudocharacter O C Γ A) :
    (Θ.comap h).comap h' = Θ.comap (h.comp h') :=
  ext_apply fun _ f γ ↦ by simp [Function.comp_assoc]

/-- Restriction commutes with the change of coefficients. -/
theorem map_comap (φ : A →ₐ[O] B) (h : Γ' →* Γ) (Θ : Pseudocharacter O C Γ A) :
    (Θ.comap h).map φ = (Θ.map φ).comap h :=
  ext_apply fun _ f γ ↦ by simp

end Semiring

section CommSemiring

variable {A B : Type*} [CommSemiring A] [Algebra O A] [CommSemiring B] [Algebra O B]

/-- The pseudocharacter `Θₙ(f)(γ) = f(ρ(γ))` of a homomorphism `ρ` into the points of `H`. -/
def ofHom (ρ : Γ →* WithConv (C →ₐ[O] A)) : Pseudocharacter O C Γ A where
  toAlgHom n := AlgHom.pi fun γ ↦ (tupleEval (ρ ∘ γ)).comp (tupleInvariants O C n).val
  toAlgHom_reindexInvariants ζ f γ := by simp [Function.comp_assoc]
  toAlgHom_mergeInvariants f γ := by
    simpa [Function.comp_def] using
      congrArg (fun x ↦ tupleEval x f.val) (funext (Fin.map_mergeLast ρ γ)).symm

@[simp]
theorem ofHom_apply (ρ : Γ →* WithConv (C →ₐ[O] A)) (f : tupleInvariants O C n) (γ : Fin n → Γ) :
    (ofHom ρ).toAlgHom n f γ = tupleEval (ρ ∘ γ) f.val :=
  (rfl)

/-- Conjugate homomorphisms have the same pseudocharacter. -/
@[simp]
theorem ofHom_conj (ρ : Γ →* WithConv (C →ₐ[O] A)) (g : WithConv (C →ₐ[O] A)) :
    ofHom ((MulAut.conj g : WithConv (C →ₐ[O] A) →* WithConv (C →ₐ[O] A)).comp ρ) = ofHom ρ :=
  ext_apply fun _ f γ ↦ by
    simpa [Function.comp_def] using tupleEval_conj f.property g (ρ ∘ γ)

/-- Change of coefficients of the pseudocharacter of a homomorphism. -/
@[simp]
theorem map_ofHom (φ : A →ₐ[O] B) (ρ : Γ →* WithConv (C →ₐ[O] A)) :
    (ofHom ρ).map φ = ofHom ((AlgHom.mapValue φ).comp ρ) :=
  ext_apply fun _ f γ ↦ by
    simpa [Function.comp_def] using map_tupleEval φ (ρ ∘ γ) f.val

/-- Restriction of the pseudocharacter of a homomorphism. -/
@[simp]
theorem comap_ofHom (h : Γ' →* Γ) (ρ : Γ →* WithConv (C →ₐ[O] A)) :
    (ofHom ρ).comap h = ofHom (ρ.comp h) :=
  ext_apply fun _ f γ ↦ by simp [Function.comp_assoc]

end CommSemiring

end Pseudocharacter

end TauCeti.HopfAlgebra
