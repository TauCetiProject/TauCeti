/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Invariant.Defs
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Scalar automorphisms and cocharacters

Let `G = Spec H` be an affine group over `R`, let `S` be a commutative `R`-algebra and let `σ` be
an automorphism of `S` over `R`. Then `σ` acts on the points `G(S)` and on the cocharacters `l` of
`G_S`, the latter by `BialgHom.scalarConjCocharacter`. The two actions are compatible:

* `BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom`: `σ (l(u)) = (σ l)(σ u)` for a unit
  `u` of `S`;
* `BialgHom.scalarConjCocharacter_powCocharacter` and
  `BialgHom.scalarConjCocharacter_conjCocharacter`: `σ` commutes with powers and with conjugation
  of cocharacters;
* `BialgHom.scalarConjCocharacter_trivialCocharacter`: `σ` fixes the trivial cocharacter.

The compatibility with the weight projections on a representation is
`BialgHom.smul_cocharacterWeightProj`, in
`TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.BaseChange`.

A cocharacter is fixed by `σ` if and only if it is defined over the subring of `S` fixed by `σ`
(`BialgHom.scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter`), and similarly for a set
of automorphisms
(`BialgHom.forall_mem_scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter`, and
`BialgHom.forall_mem_scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter'` if this
ring is `R`). If the automorphisms of `S` over `R` have the ring of invariants `R`, for instance for
a Galois extension of fields, a cocharacter fixed by all of them is defined over `R`
(`BialgHom.forall_scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter`).

The main result is a rigidity statement for an automorphism `σ` of an algebra `L` and a unit `u` of
`L` such that, for `n ≠ 0`, the equation `σ c = uⁿ c` has only the solution `c = 0` in `L`. This
holds if `L` is a field with a valuation `v` preserved by `σ` and `v u ≠ 1`
(`Valuation.eq_zero_of_apply_eq_zpow_mul`). Let `l` and `l'` be cocharacters of `G_L` fixed by `σ`.
If a point `g ∈ G(L)` satisfies the single equation `l'(u) σ(g) = g l(u)`, then `g l(T) = l'(T) g`
(`TauCeti.Cocharacter.constPoint_mul_genericPoint_eq_of_mul_mapValue_eq`), so `l' = g l g⁻¹`
(`BialgHom.conjCocharacter_eq_of_mul_mapValue_eq`), and `σ` fixes `g`
(`TauCeti.Cocharacter.mapValue_eq_self_of_mul_mapValue_eq`). In particular a cocharacter fixed by
`σ` is determined by its value at `u`. The first and the last statement also hold for affine
monoids, because `l'(T)` is invertible in any case.

The proof considers the point `P = l'(T)⁻¹ g l(T)` with values in the Laurent polynomials.
Applying `σ` to its coefficients gives the same point as substituting `u T` for `T`, so
the coefficient `c` of `Tⁿ` in any of its values satisfies `σ c = uⁿ c`. By assumption `c = 0` for
`n ≠ 0`. So `P` is constant, and its value at `T = 1` is `g`.

## References

* M. Rapoport, T. Zink, *Period Spaces for p-divisible Groups*, Annals of Mathematics Studies 141
  (1996), §1.7–1.9, where the rigidity statement is used for decent elements.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
-/

public section

open TensorProduct WithConv TauCeti TauCeti.Cocharacter

namespace BialgHom

variable {R S H : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

section Points

variable [Semiring H] [Bialgebra R H] {A B : Type*}
variable [CommSemiring A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
variable [CommSemiring B] [Algebra S B] [Algebra R B] [IsScalarTower R S B]

/-- **The values of a transported cocharacter.** Let `φ : A → B` be a map of value algebras that
is semilinear along `σ`. Applied to the value `l(u)` at a unit `u` of `A`, it gives the value of
the cocharacter `σ l` at `φ u`. -/
theorem mapValue_baseChangePointsMulEquiv_symm_pointsHom (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S)
    {φ : A →ₐ[R] B} (hφ : ∀ s, φ (algebraMap S A s) = algebraMap S B (σ s)) (u : Aˣ) :
    AlgHom.mapValue φ ((AlgHom.baseChangePointsMulEquiv (k := R)).symm (pointsHom A l u)) =
      (AlgHom.baseChangePointsMulEquiv (k := R)).symm
        (pointsHom B (l.scalarConjCocharacter σ) (Units.map φ.toMonoidHom u)) := by
  have hc : (φ : A →+* B).comp (algebraMap S A) = (algebraMap S B).comp (σ.toRingEquiv : S →+* S) :=
    RingHom.ext hφ
  ext h
  have key := LaurentPolynomial.hom_eval₂ (l (1 ⊗ₜ h)) (algebraMap S A) (φ : A →+* B) u
  rw [hc, ← LaurentPolynomial.eval₂_mapRingHom, ← AddMonoidAlgebra.toRingHom_mapRingEquiv] at key
  simpa [pointsHom_apply, BialgHom.mapDomain_apply, laurentEval_eq_eval₂] using key

/-- Applying `σ` to the coefficients of the generic point `l(T)` gives the generic point of the
cocharacter `σ l`. -/
theorem mapValue_baseChangePointsMulEquiv_symm_genericPoint (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ (σ : S →ₐ[R] S))
        ((AlgHom.baseChangePointsMulEquiv (k := R)).symm (genericPoint S l)) =
      (AlgHom.baseChangePointsMulEquiv (k := R)).symm
        (genericPoint S (l.scalarConjCocharacter σ)) := by
  ext h
  simp [genericPoint_ofConv]

/-- The trivial cocharacter is fixed by the automorphisms of the coefficients. -/
@[simp]
theorem scalarConjCocharacter_trivialCocharacter (σ : S ≃ₐ[R] S) :
    (trivialCocharacter S (S ⊗[R] H)).scalarConjCocharacter σ =
      trivialCocharacter S (S ⊗[R] H) := by
  apply genericPoint_injective
  apply (AlgHom.baseChangePointsMulEquiv (k := R)).symm.injective
  rw [← mapValue_baseChangePointsMulEquiv_symm_genericPoint]
  simp only [genericPoint_self, toAlgHom_convOne, map_one]

/-- The action of `σ` on cocharacters commutes with taking powers. -/
theorem scalarConjCocharacter_powCocharacter (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) (n : ℤ) :
    (l.powCocharacter n).scalarConjCocharacter σ =
      (l.scalarConjCocharacter σ).powCocharacter n := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, coe_toAlgHom, scalarConjCocharacter_one_tmul,
    powCocharacter_apply]
  have hσ (p : LaurentPolynomial S) : AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv p =
      AddMonoidAlgebra.mapRingHom ℤ (σ.toRingEquiv : S →+* S) p :=
    DFunLike.congr_fun (AddMonoidAlgebra.toRingHom_mapRingEquiv σ.toRingEquiv) p
  rw [hσ, hσ, AddMonoidAlgebra.mapRingHom_mapDomain]

/-- The action of `σ` on cocharacters commutes with passing to the opposite cocharacter. -/
@[simp]
theorem scalarConjCocharacter_oppositeCocharacter (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    l.oppositeCocharacter.scalarConjCocharacter σ =
      (l.scalarConjCocharacter σ).oppositeCocharacter := by
  rw [← powCocharacter_neg_one, scalarConjCocharacter_powCocharacter, powCocharacter_neg_one]

/-- The automorphisms of the coefficients act on the cocharacters of a commutative group by
homomorphisms. -/
@[simp]
theorem scalarConjCocharacter_convMul [Coalgebra.IsCocomm R H] (σ : S ≃ₐ[R] S)
    (l l' : WithConv (S ⊗[R] H →ₐc[S] LaurentPolynomial S)) :
    (l * l').ofConv.scalarConjCocharacter σ =
      (toConv (l.ofConv.scalarConjCocharacter σ) *
        toConv (l'.ofConv.scalarConjCocharacter σ)).ofConv := by
  have h (m m' : WithConv (S ⊗[R] H →ₐc[S] LaurentPolynomial S)) :
      genericPoint S (m * m').ofConv = genericPoint S m.ofConv * genericPoint S m'.ofConv := by
    simp only [genericPoint_self, toAlgHom_convMul]
  apply genericPoint_injective
  apply (AlgHom.baseChangePointsMulEquiv (k := R)).symm.injective
  rw [← mapValue_baseChangePointsMulEquiv_symm_genericPoint, h, h]
  simp only [map_mul, mapValue_baseChangePointsMulEquiv_symm_genericPoint]

end Points

section Conj

variable [CommSemiring H] [HopfAlgebra R H]

/-- The action of `σ` on cocharacters is compatible with conjugation by points. -/
theorem scalarConjCocharacter_conjCocharacter (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) (g : WithConv (H →ₐ[R] S)) :
    (l.conjCocharacter (AlgHom.baseChangePointsMulEquiv g)).scalarConjCocharacter σ =
      (l.scalarConjCocharacter σ).conjCocharacter
        (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (σ : S →ₐ[R] S) g)) := by
  apply genericPoint_injective
  apply (AlgHom.baseChangePointsMulEquiv (k := R)).symm.injective
  rw [← mapValue_baseChangePointsMulEquiv_symm_genericPoint]
  simp only [genericPoint_self_conjCocharacter, ← baseChangePointsMulEquiv_constPoint, map_mul,
    map_inv, MulEquiv.symm_apply_apply, mapValue_baseChangePointsMulEquiv_symm_genericPoint,
    mapValue_constPoint]

end Conj

section Descent

variable [Semiring H] [Bialgebra R H]
variable (K : Type*) [CommSemiring K] [Algebra R K] [Algebra K S] [IsScalarTower R K S]

/-- **Descent of cocharacters to a ring of invariants.** Let `K` be the subring of `S` fixed by a
set `Γ` of automorphisms. A cocharacter of `G_S` is fixed by all automorphisms in `Γ` if and only
if it is the base change of a cocharacter of `G_K`. -/
theorem forall_mem_scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter
    {Γ : Set (S ≃ₐ[R] S)} (hK : Function.Injective (algebraMap K S))
    (hΓ : {s | ∀ σ ∈ Γ, σ s = s} = Set.range (algebraMap K S))
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    (∀ σ ∈ Γ, l.scalarConjCocharacter σ = l) ↔ ∃ l₀ : K ⊗[R] H →ₐc[K] LaurentPolynomial K,
      (l₀.baseChangeCocharacter S).comp
        (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).symm.toBialgHom = l := by
  constructor
  · intro hl
    let ι : LaurentPolynomial K →ₐ[R] LaurentPolynomial S :=
      AddMonoidAlgebra.mapAlgHom ℤ (IsScalarTower.toAlgHom R K S)
    have hfun : ⇑ι = AddMonoidAlgebra.map (algebraMap K S : K →+ S) := by
      ext p n
      simp [ι]
    have hι : Function.Injective ι := hfun ▸ AddMonoidAlgebra.map_injective _ hK
    -- The coefficients of `l` on `H` are fixed by `Γ`, so they come from `K`.
    have hr (x : H) : l (1 ⊗ₜ x) ∈ ι.range := by
      rw [← SetLike.mem_coe, AlgHom.coe_range, hfun, AddMonoidAlgebra.range_map]
      refine fun n ↦ hΓ.le fun σ hσ ↦ ?_
      have := congrArg (fun p ↦ p.coeff n) (scalarConjCocharacter_one_tmul σ l x)
      simpa [hl σ hσ] using this.symm
    obtain ⟨f, hf⟩ := (AlgHom.mem_mrange_mapValue_iff (H := H) hι (f := toConv
      ((l.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight))).mpr hr
    refine exists_baseChangeCocharacter_comp_eq hK l f.ofConv fun x ↦ ?_
    have hx : ι (f.ofConv x) = l (1 ⊗ₜ x) := by
      simpa using DFunLike.congr_fun (congrArg ofConv hf) x
    rw [← hx]
    ext n
    simp [ι, Algebra.ofId_apply]
  · rintro ⟨l₀, rfl⟩ σ hσ
    rw [scalarConjCocharacter_baseChangeCocharacter_tower K (τ := 1)
      fun x ↦ hΓ.ge (Set.mem_range_self x) σ hσ, scalarConjCocharacter_one]

/-- **Descent of cocharacters to a fixed ring.** Let `K` be the subring of `S` fixed by an
automorphism `σ`. A cocharacter of `G_S` is fixed by `σ` if and only if it is the base change of a
cocharacter of `G_K`. -/
theorem scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter {σ : S ≃ₐ[R] S}
    (hK : Function.Injective (algebraMap K S)) (hσ : {s | σ s = s} = Set.range (algebraMap K S))
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    l.scalarConjCocharacter σ = l ↔ ∃ l₀ : K ⊗[R] H →ₐc[K] LaurentPolynomial K,
      (l₀.baseChangeCocharacter S).comp
        (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).symm.toBialgHom = l := by
  simpa using forall_mem_scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter K
    (Γ := {σ}) hK (by simpa using hσ) l

/-- **Descent of cocharacters to the base ring.** Let `R` be the subring of `S` fixed by a set `Γ`
of automorphisms. A cocharacter of `G_S` is fixed by all automorphisms in `Γ` if and only if it is
the base change of a cocharacter of `G`. -/
theorem forall_mem_scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter'
    {Γ : Set (S ≃ₐ[R] S)} (hR : Function.Injective (algebraMap R S))
    (hΓ : {s | ∀ σ ∈ Γ, σ s = s} = Set.range (algebraMap R S))
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    (∀ σ ∈ Γ, l.scalarConjCocharacter σ = l) ↔
      ∃ l₀ : H →ₐc[R] LaurentPolynomial R, l₀.baseChangeCocharacter S = l := by
  refine ⟨fun hl ↦ ?_, ?_⟩
  · obtain ⟨l₁, rfl⟩ :=
      (forall_mem_scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter R hR hΓ l).mp hl
    refine ⟨l₁.comp (Bialgebra.TensorProduct.lid R H).symm.toBialgHom, ?_⟩
    refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
    simp
  · rintro ⟨l₀, rfl⟩ σ -
    exact scalarConjCocharacter_baseChangeCocharacter σ l₀

/-- **Galois descent of cocharacters.** If the automorphisms of `S` over `R` have the ring of
invariants `R`, a cocharacter of `G_S` is fixed by all of them if and only if it is the base change
of a cocharacter of `G`. -/
theorem forall_scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter
    [Algebra.IsInvariant R S (S ≃ₐ[R] S)] (hR : Function.Injective (algebraMap R S))
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    (∀ σ : S ≃ₐ[R] S, l.scalarConjCocharacter σ = l) ↔
      ∃ l₀ : H →ₐc[R] LaurentPolynomial R, l₀.baseChangeCocharacter S = l := by
  have hinv : {s : S | ∀ σ ∈ (Set.univ : Set (S ≃ₐ[R] S)), σ s = s} =
      Set.range (algebraMap R S) :=
    Set.Subset.antisymm
      (fun s hs ↦ Algebra.IsInvariant.isInvariant (G := S ≃ₐ[R] S) s fun σ ↦
        (AlgEquiv.smul_def σ s).trans (hs σ trivial))
      (Set.range_subset_iff.mpr fun r σ _ ↦ σ.commutes r)
  simpa using forall_mem_scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter' hR hinv l

end Descent

end BialgHom

section Rigidity

variable {E L H : Type*} [CommSemiring E] [CommSemiring L] [Algebra E L]
variable {σ : L ≃ₐ[E] L} {u : Lˣ}

namespace TauCeti.Cocharacter

variable [Semiring H] [Bialgebra E H]
variable {l l' : L ⊗[E] H →ₐc[L] LaurentPolynomial L} {g : WithConv (H →ₐ[E] L)}

/-- Rescaling the variable of the generic point `l(T)`, viewed as a point of `G`, by `u` multiplies
it by `l(u)`. -/
private theorem mapValue_rescale_baseChangePointsMulEquiv_symm_genericPoint
    (l : L ⊗[E] H →ₐc[L] LaurentPolynomial L) (u : Lˣ) :
    AlgHom.mapValue ((LaurentPolynomial.rescale L u).restrictScalars E)
        ((AlgHom.baseChangePointsMulEquiv (k := E)).symm (genericPoint L l)) =
      constPoint L ((AlgHom.baseChangePointsMulEquiv (k := E)).symm (pointsHom L l u)) *
        (AlgHom.baseChangePointsMulEquiv (k := E)).symm (genericPoint L l) := by
  have h := congrArg (AlgHom.baseChangePointsMulEquiv (k := E)).symm
    (l.mapValue_rescale_genericPoint (A := L) u)
  rwa [AlgHom.baseChangePointsMulEquiv_symm_mapValue, map_mul, AlgHom.restrictScalars_self,
    baseChangePointsMulEquiv_symm_constPoint] at h

/-- A point `P` with values in the Laurent polynomials is constant if applying `σ` to its
coefficients has the same effect as rescaling its variable by `u`: the coefficients `c` of `Tⁿ`
satisfy `σ c = uⁿ c`, so they vanish for `n ≠ 0` by the assumption on `u`. -/
private theorem eq_constPoint_of_mapValue_eq_mapValue_rescale
    (hu : ∀ n : ℤ, n ≠ 0 → ∀ c, σ c = ((u ^ n : Lˣ) : L) * c → c = 0)
    {P : WithConv (H →ₐ[E] LaurentPolynomial L)}
    (hP : AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ (σ : L →ₐ[E] L)) P =
      AlgHom.mapValue ((LaurentPolynomial.rescale L u).restrictScalars E) P) :
    P = constPoint L
      (AlgHom.mapValue ((laurentEval (R := L) (1 : Lˣ)).restrictScalars E) P) := by
  have hcoeff (h : H) (n : ℤ) (hn : n ≠ 0) : (P.ofConv h).coeff n = 0 := by
    have h₁ : σ ((P.ofConv h).coeff n) = ((u ^ n : Lˣ) : L) * (P.ofConv h).coeff n := by
      simpa [LaurentPolynomial.coeff_rescale] using
        congrArg (fun Q ↦ (WithConv.ofConv Q h).coeff n) hP
    exact hu n hn _ h₁
  ext h n
  have hconst : P.ofConv h = LaurentPolynomial.C ((P.ofConv h).coeff 0) := by
    ext n
    rw [LaurentPolynomial.C_apply]
    split_ifs with hn
    · rw [hn]
    · exact hcoeff h n hn
  rw [constPoint_ofConv_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, hconst]
  simp

/-- The heart of the rigidity argument: the point `l'(T)⁻¹ g l(T)` is constant. The inverse of
`l'(T)` is written as the generic point of the opposite cocharacter. -/
private theorem baseChangePointsMulEquiv_symm_genericPoint_mul_constPoint_mul_eq
    (hu : ∀ n : ℤ, n ≠ 0 → ∀ c, σ c = ((u ^ n : Lˣ) : L) * c → c = 0)
    (hl : l.scalarConjCocharacter σ = l) (hl' : l'.scalarConjCocharacter σ = l')
    (hg : pointsHom L l' u * AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (σ : L →ₐ[E] L) g) =
      AlgHom.baseChangePointsMulEquiv g * pointsHom L l u) :
    (AlgHom.baseChangePointsMulEquiv (k := E)).symm (genericPoint L l'.oppositeCocharacter) *
        constPoint L g * (AlgHom.baseChangePointsMulEquiv (k := E)).symm (genericPoint L l) =
      constPoint L g := by
  let e₀ := (AlgHom.baseChangePointsMulEquiv (k := E) (K := L) (A := H) (R := L)).symm
  have hg₀ : AlgHom.mapValue (σ : L →ₐ[E] L) g =
      e₀ (pointsHom L l'.oppositeCocharacter u) * g * e₀ (pointsHom L l u) := by
    have h := congrArg (fun x ↦ e₀ (pointsHom L l' u⁻¹ * x)) hg
    simpa [e₀, ← mul_assoc, ← map_mul (pointsHom L l')] using h
  have hopp : l'.oppositeCocharacter.scalarConjCocharacter σ = l'.oppositeCocharacter := by
    rw [BialgHom.scalarConjCocharacter_oppositeCocharacter, hl']
  have hcomm := (l'.oppositeCocharacter.constPoint_pointsHom_commute_genericPoint u).map
    (AlgHom.baseChangePointsMulEquiv (k := E)).symm
  rw [baseChangePointsMulEquiv_symm_constPoint] at hcomm
  rw [eq_constPoint_of_mapValue_eq_mapValue_rescale hu (P := _ * _ * _) (by
    simp only [map_mul, mapValue_rescale_baseChangePointsMulEquiv_symm_genericPoint,
      BialgHom.mapValue_baseChangePointsMulEquiv_symm_genericPoint, mapValue_constPoint,
      mapValue_rescale_constPoint, hl, hopp, hg₀, e₀, hcomm.eq, mul_assoc])]
  -- The value of a generic point at `T = 1` is trivial.
  have hm (m : L ⊗[E] H →ₐc[L] LaurentPolynomial L) :
      AlgHom.mapValue ((laurentEval (R := L) (1 : Lˣ)).restrictScalars E)
        ((AlgHom.baseChangePointsMulEquiv (k := E)).symm (genericPoint L m)) = 1 := by
    have h := congrArg e₀ (m.mapValue_laurentEval_genericPoint (A := L) 1)
    rwa [map_one, map_one, AlgHom.baseChangePointsMulEquiv_symm_mapValue,
      AlgHom.restrictScalars_self] at h
  simp only [map_mul, hm, mapValue_laurentEval_constPoint, one_mul, mul_one]

/-- **Rigidity on generic points.** Let `l` and `l'` be cocharacters of `G_L` fixed by an
automorphism `σ`, and let `u` be a unit such that `σ c = uⁿ c` implies `c = 0` for `n ≠ 0`. If a
point `g` satisfies `l'(u) σ(g) = g l(u)`, then `g l(T) = l'(T) g`. -/
theorem constPoint_mul_genericPoint_eq_of_mul_mapValue_eq
    (hu : ∀ n : ℤ, n ≠ 0 → ∀ c, σ c = ((u ^ n : Lˣ) : L) * c → c = 0)
    (hl : l.scalarConjCocharacter σ = l) (hl' : l'.scalarConjCocharacter σ = l')
    (hg : pointsHom L l' u * AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (σ : L →ₐ[E] L) g) =
      AlgHom.baseChangePointsMulEquiv g * pointsHom L l u) :
    constPoint L (AlgHom.baseChangePointsMulEquiv g) * genericPoint L l =
      genericPoint L l' * constPoint L (AlgHom.baseChangePointsMulEquiv g) := by
  have h := congrArg (AlgHom.baseChangePointsMulEquiv (k := E) (K := L))
    (baseChangePointsMulEquiv_symm_genericPoint_mul_constPoint_mul_eq hu hl hl' hg)
  simp only [map_mul, MulEquiv.apply_symm_apply, baseChangePointsMulEquiv_constPoint] at h
  -- Multiply by `l'(T)`, the inverse of the generic point of the opposite cocharacter.
  have hinv := genericPoint_oppositeCocharacter_mul_genericPoint (A := L) l'.oppositeCocharacter
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hinv
  conv_rhs => rw [← h, ← mul_assoc, ← mul_assoc, hinv, one_mul]

/-- **Rigidity of points.** Let `l` and `l'` be cocharacters of `G_L` fixed by an automorphism
`σ`, and let `u` be a unit such that `σ c = uⁿ c` implies `c = 0` for `n ≠ 0`. A point `g` with
`l'(u) σ(g) = g l(u)` is fixed by `σ`. -/
theorem mapValue_eq_self_of_mul_mapValue_eq
    (hu : ∀ n : ℤ, n ≠ 0 → ∀ c, σ c = ((u ^ n : Lˣ) : L) * c → c = 0)
    (hl : l.scalarConjCocharacter σ = l) (hl' : l'.scalarConjCocharacter σ = l')
    (hg : pointsHom L l' u * AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (σ : L →ₐ[E] L) g) =
      AlgHom.baseChangePointsMulEquiv g * pointsHom L l u) :
    AlgHom.mapValue (σ : L →ₐ[E] L) g = g := by
  -- Evaluate `g l(T) = l'(T) g` at `T = u`.
  have h := BialgHom.mapValue_mul_pointsHom_of_constPoint_mul_genericPoint
    (constPoint_mul_genericPoint_eq_of_mul_mapValue_eq hu hl hl' hg) (AlgHom.id L L) u
  rw [AlgHom.mapValue_id, MonoidHom.id_apply, ← hg] at h
  exact AlgHom.baseChangePointsMulEquiv.injective
    (((Group.isUnit u).map (pointsHom L l')).mul_left_cancel h)

end TauCeti.Cocharacter

variable [CommSemiring H] [HopfAlgebra E H]
variable {l l' : L ⊗[E] H →ₐc[L] LaurentPolynomial L} {g : WithConv (H →ₐ[E] L)}

/-- **Rigidity of cocharacters.** Let `l` and `l'` be cocharacters of `G_L` fixed by an
automorphism `σ`, and let `u` be a unit such that `σ c = uⁿ c` implies `c = 0` for `n ≠ 0`. If a
point `g` satisfies `l'(u) σ(g) = g l(u)`, then `g` conjugates `l` to `l'`. -/
theorem BialgHom.conjCocharacter_eq_of_mul_mapValue_eq
    (hu : ∀ n : ℤ, n ≠ 0 → ∀ c, σ c = ((u ^ n : Lˣ) : L) * c → c = 0)
    (hl : l.scalarConjCocharacter σ = l) (hl' : l'.scalarConjCocharacter σ = l')
    (hg : pointsHom L l' u * AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (σ : L →ₐ[E] L) g) =
      AlgHom.baseChangePointsMulEquiv g * pointsHom L l u) :
    l.conjCocharacter (AlgHom.baseChangePointsMulEquiv g) = l' :=
  genericPoint_injective <| by
    rw [genericPoint_self_conjCocharacter, mul_inv_eq_iff_eq_mul,
      constPoint_mul_genericPoint_eq_of_mul_mapValue_eq hu hl hl' hg]

end Rigidity
