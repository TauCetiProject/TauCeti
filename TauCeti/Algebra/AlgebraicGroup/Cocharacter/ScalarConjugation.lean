/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Scalar automorphisms and cocharacters

Let `G = Spec H` be an affine group over `R`, let `S` be a commutative `R`-algebra and let `σ` be
an automorphism of `S` over `R`. Then `σ` acts on the points `G(S)` and on the cocharacters `l` of
`G_S`, the latter by `BialgHom.scalarConjCocharacter`. The two actions are compatible:

* `BialgHom.mapValue_symm_pointsHom`: `σ (l(u)) = (σ l)(σ u)` for a unit `u` of `S`;
* `BialgHom.scalarConjCocharacter_powCocharacter` and
  `BialgHom.scalarConjCocharacter_conjCocharacter`: `σ` commutes with powers and with conjugation
  of cocharacters;
* `BialgHom.smul_cocharacterWeightProj`: on `S ⊗ V`, for a representation `V` of `G`, `σ` carries
  the weight projections of `l` to those of `σ l`.

A cocharacter is fixed by `σ` if and only if it is defined over the subring of `S` fixed by `σ`
(`BialgHom.scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter`).

The main result is a rigidity statement over a field `L` with a valuation `v` preserved by `σ`. Let
`u ∈ Lˣ` have `v u ≠ 1`, and let `l` and `l'` be cocharacters of `G_L` fixed by `σ`. If a point
`g ∈ G(L)` satisfies the single equation `l'(u) σ(g) = g l(u)`, then `l' = g l g⁻¹`
(`BialgHom.conjCocharacter_eq_of_mul_mapValue_eq`) and `σ` fixes `g`
(`BialgHom.mapValue_eq_self_of_mul_mapValue_eq`). In particular a cocharacter fixed by `σ` is
determined by its value at `u`.

The proof considers the point `P = l'(T)⁻¹ g l(T)` with values in the Laurent polynomials.
Applying `σ` to its coefficients gives the same point as substituting `u T` for `T`, so
the coefficient `c` of `Tⁿ` in any of its values satisfies `σ c = uⁿ c`. Taking valuations, `c = 0`
for `n ≠ 0`. So `P` is constant, and its value at `T = 1` is `g`.

## References

* M. Rapoport, T. Zink, *Period Spaces for p-divisible Groups*, Annals of Mathematics Studies 141
  (1996), §1.7–1.9, where the rigidity statement is used for decent elements.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
-/

public section

open TensorProduct WithConv TauCeti TauCeti.Cocharacter

/-- The iterates of the action of an automorphism `σ` on points are the actions of the powers of
`σ`. -/
theorem AlgHom.iterate_mapValue_algEquiv {R S H : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Semiring H] [Bialgebra R H] (σ : S ≃ₐ[R] S) (n : ℕ)
    (g : WithConv (H →ₐ[R] S)) :
    (AlgHom.mapValue (σ : S →ₐ[R] S))^[n] g =
      AlgHom.mapValue ((σ ^ n : S ≃ₐ[R] S) : S →ₐ[R] S) g := by
  induction n with
  | zero => ext h; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, AlgHom.mapValue_mapValue]
    congr 2
    ext x
    simp [pow_succ']

namespace BialgHom

variable {R S H : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

section Points

variable [Semiring H] [Bialgebra R H] {A B : Type*}
variable [CommSemiring A] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
variable [CommSemiring B] [Algebra S B] [Algebra R B] [IsScalarTower R S B]

/-- **The values of a transported cocharacter.** Let `φ : A → B` be a map of value algebras that
is semilinear along `σ`. Applied to the value `l(u)` at a unit `u` of `A`, it gives the value of
the cocharacter `σ l` at `φ u`. -/
theorem mapValue_symm_pointsHom (σ : S ≃ₐ[R] S) (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S)
    {φ : A →ₐ[R] B} (hφ : ∀ s, φ (algebraMap S A s) = algebraMap S B (σ s)) (u : Aˣ) :
    AlgHom.mapValue φ ((AlgHom.baseChangePointsMulEquiv (k := R)).symm (pointsHom A l u)) =
      (AlgHom.baseChangePointsMulEquiv (k := R)).symm
        (pointsHom B (l.scalarConjCocharacter σ) (Units.map φ.toMonoidHom u)) := by
  have key (p : LaurentPolynomial S) : φ (laurentEval (R := S) u p) =
      laurentEval (R := S) (Units.map φ.toMonoidHom u)
        (AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv p) := by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n a =>
      have hC : AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv
          (LaurentPolynomial.C a * LaurentPolynomial.T n) =
            LaurentPolynomial.C (σ a) * LaurentPolynomial.T n := by
        ext m
        rw [AddMonoidAlgebra.coeff_mapRingEquiv, LaurentPolynomial.coeff_C_mul_T,
          LaurentPolynomial.coeff_C_mul_T]
        split_ifs <;> simp
      rw [hC]
      simp [hφ, ← map_zpow]
  ext h
  simpa [pointsHom_apply, BialgHom.mapDomain_apply] using key (l (1 ⊗ₜ h))

/-- Applying `σ` to the coefficients of the generic point `l(T)` gives the generic point of the
cocharacter `σ l`. -/
theorem mapValue_symm_genericPoint (σ : S ≃ₐ[R] S) (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ (σ : S →ₐ[R] S))
        ((AlgHom.baseChangePointsMulEquiv (k := R)).symm (genericPoint S l)) =
      (AlgHom.baseChangePointsMulEquiv (k := R)).symm
        (genericPoint S (l.scalarConjCocharacter σ)) := by
  ext h
  simp [genericPoint_ofConv]

/-- The action of `σ` on cocharacters commutes with taking powers. -/
theorem scalarConjCocharacter_powCocharacter (σ : S ≃ₐ[R] S)
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) (n : ℤ) :
    (l.powCocharacter n).scalarConjCocharacter σ =
      (l.scalarConjCocharacter σ).powCocharacter n := by
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun h ↦ ?_))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, coe_toAlgHom, scalarConjCocharacter_one_tmul,
    powCocharacter_apply]
  have hσ (p : LaurentPolynomial S) : (AddMonoidAlgebra.mapRingEquiv ℤ σ.toRingEquiv p).coeff =
      p.coeff.mapRange σ (map_zero σ) := Finsupp.ext fun m ↦ by simp
  ext m
  rw [hσ, AddMonoidAlgebra.coeff_mapDomain, AddMonoidAlgebra.coeff_mapDomain, hσ,
    Finsupp.mapDomain_mapRange _ _ _ _ (map_add σ)]

end Points

section Weight

variable [Semiring H] [Bialgebra R H] (V : Type*) [AddCommMonoid V] [Module R V] [Comodule R H V]

/-- **Weight projections and scalar automorphisms.** On the scalar extension `S ⊗ V` of a
representation `V`, the automorphism `σ` carries the projection to weight `n` for the cocharacter
`l` to the projection to weight `n` for `σ l`. -/
theorem smul_cocharacterWeightProj (σ : S ≃ₐ[R] S) (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S)
    (n : ℤ) (x : S ⊗[R] V) :
    letI := Comodule.baseChange (R := R) (H := H) (M := V) S
    σ • l.cocharacterWeightProj (S ⊗[R] V) n x =
      (l.scalarConjCocharacter σ).cocharacterWeightProj (S ⊗[R] V) n (σ • x) := by
  let _ := Comodule.baseChange (R := R) (H := H) (M := V) S
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, ScalarAut.smul_add_tensor, hx, hy]
  | tmul s v =>
    rw [ScalarAut.smul_tmul, ← mul_one s, map_mul, map_one, ← smul_eq_mul, ← smul_eq_mul,
      ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, map_smul,
      ScalarAut.smul_smulₛₗ, cocharacterWeightProj_apply, cocharacterWeightProj_apply]
    congr 1
    simp only [Comodule.baseChange_coact, Comodule.baseChangeCoact_tmul]
    induction Comodule.coact (R := R) (C := H) v using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, ScalarAut.smul_add_tensor, hx, hy]
    | tmul v h => simp [ScalarAut.smul_smulₛₗ]

end Weight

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
  rw [← mapValue_symm_genericPoint]
  simp only [genericPoint_conjCocharacter, ← constPoint_mapValue_ofId, Algebra.ofId_self,
    AlgHom.mapValue_id, MonoidHom.id_apply, ← baseChangePointsMulEquiv_constPoint, map_mul,
    map_inv, MulEquiv.symm_apply_apply, mapValue_symm_genericPoint, mapValue_constPoint]

end Conj

section Descent

variable [Semiring H] [Bialgebra R H]
variable (K : Type*) [CommSemiring K] [Algebra R K] [Algebra K S] [IsScalarTower R K S]

variable {K} in
/-- A cocharacter `l` of `G_S` is the base change of a cocharacter of `G_K` if the Laurent
polynomials `l (1 ⊗ h)` have coefficients in `K`, by way of an algebra homomorphism `f`. -/
private theorem exists_baseChangeCocharacter_comp_eq (hK : Function.Injective (algebraMap K S))
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) (f : H →ₐ[R] LaurentPolynomial K)
    (hf : ∀ h, AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId K S) (f h) = l (1 ⊗ₜ h)) :
    ∃ l₀ : K ⊗[R] H →ₐc[K] LaurentPolynomial K, (l₀.baseChangeCocharacter S).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).symm.toBialgHom = l := by
  let f' : K ⊗[R] H →ₐ[K] LaurentPolynomial K := AlgHom.liftEquiv R K H _ f
  let F : S ⊗[K] (K ⊗[R] H) →ₐc[S] S ⊗[K] LaurentPolynomial K :=
    ((AddMonoidAlgebra.scalarTensorBialgEquiv K S (G := ℤ)).symm.toBialgHom.comp l).comp
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).toBialgHom
  have hl (x : K ⊗[R] H) :
      l (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S (1 ⊗ₜ x)) =
        AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId K S) (f' x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a x =>
      rw [Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_tmul,
        ← Algebra.algebraMap_eq_smul_one, ← mul_one (algebraMap K S a), ← smul_eq_mul,
        ← TensorProduct.smul_tmul', map_smul]
      simp [f', hf]
  have hF (x : K ⊗[R] H) : F (1 ⊗ₜ x) = 1 ⊗ₜ f' x := by
    apply EquivLike.injective (AddMonoidAlgebra.scalarTensorBialgEquiv K S (G := ℤ))
    rw [AddMonoidAlgebra.scalarTensorBialgEquiv_tmul, one_smul, ← hl]
    exact BialgEquiv.apply_symm_apply _ _
  refine ⟨ofBaseChange hK f' F hF, ?_⟩
  refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
  simp [f', hf]

/-- **Descent of cocharacters to a fixed ring.** Let `K` be the subring of `S` fixed by an
automorphism `σ`. A cocharacter of `G_S` is fixed by `σ` if and only if it is the base change of a
cocharacter of `G_K`. -/
theorem scalarConjCocharacter_eq_self_iff_exists_baseChangeCocharacter {σ : S ≃ₐ[R] S}
    (hK : Function.Injective (algebraMap K S)) (hσ : {s | σ s = s} = Set.range (algebraMap K S))
    (l : S ⊗[R] H →ₐc[S] LaurentPolynomial S) :
    l.scalarConjCocharacter σ = l ↔ ∃ l₀ : K ⊗[R] H →ₐc[K] LaurentPolynomial K,
      (l₀.baseChangeCocharacter S).comp
        (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R K H S).symm.toBialgHom = l := by
  constructor
  · intro h
    let ι : LaurentPolynomial K →ₐ[R] LaurentPolynomial S :=
      AddMonoidAlgebra.mapAlgHom ℤ (IsScalarTower.toAlgHom R K S)
    have hfun : ⇑ι = AddMonoidAlgebra.map (algebraMap K S : K →+ S) := by
      ext p n
      simp [ι]
    have hι : Function.Injective ι := hfun ▸ AddMonoidAlgebra.map_injective _ hK
    have hrange : {p | AddMonoidAlgebra.mapAlgHom ℤ (σ : S →ₐ[R] S) p = p} = Set.range ι := by
      rw [hfun, AddMonoidAlgebra.range_map]
      ext p
      simp [← hσ, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
    -- The generic point of `l` is fixed by `σ`, so it has coefficients in `K`.
    obtain ⟨f, hf⟩ := (AlgHom.mem_mrange_mapValue_iff_mapValue_eq hι hrange).2
      ((mapValue_symm_genericPoint σ l).trans (by rw [h]))
    refine exists_baseChangeCocharacter_comp_eq hK l f.ofConv fun x ↦ ?_
    have hx : ι (f.ofConv x) = l (1 ⊗ₜ x) := by
      simpa [genericPoint_ofConv] using DFunLike.congr_fun (congrArg ofConv hf) x
    rw [← hx]
    ext n
    simp [ι, Algebra.ofId_apply]
  · rintro ⟨l₀, rfl⟩
    refine coe_toAlgHom_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun x ↦ ?_))
    have hfix (a : K) : σ (algebraMap K S a) = algebraMap K S a :=
      hσ.ge (Set.mem_range_self a)
    ext n
    simp [Algebra.ofId_apply, hfix]

end Descent

section Rigidity

variable {E L : Type*} [CommSemiring E] [Field L] [Algebra E L]
variable [CommSemiring H] [HopfAlgebra E H]
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
variable {σ : L ≃ₐ[E] L} {u : Lˣ} {l l' : L ⊗[E] H →ₐc[L] LaurentPolynomial L}
variable {g : WithConv (H →ₐ[E] L)}

/-- Rescaling the variable of the generic point `l(T)`, viewed as a point of `G`, by `u` multiplies
it by `l(u)`. -/
private theorem mapValue_rescale_symm_genericPoint (l : L ⊗[E] H →ₐc[L] LaurentPolynomial L)
    (u : Lˣ) :
    AlgHom.mapValue ((LaurentPolynomial.rescale L u).restrictScalars E)
        ((AlgHom.baseChangePointsMulEquiv (k := E)).symm (genericPoint L l)) =
      constPoint L ((AlgHom.baseChangePointsMulEquiv (k := E)).symm (pointsHom L l u)) *
        (AlgHom.baseChangePointsMulEquiv (k := E)).symm (genericPoint L l) := by
  have h := congrArg (AlgHom.baseChangePointsMulEquiv (k := E)).symm
    (l.mapValue_rescale_genericPoint (A := L) u)
  rw [AlgHom.baseChangePointsMulEquiv_symm_mapValue, map_mul] at h
  refine h.trans (congrArg (· * _) ?_)
  rw [MulEquiv.symm_apply_eq, baseChangePointsMulEquiv_constPoint, MulEquiv.apply_symm_apply]

/-- A point `P` with values in the Laurent polynomials is constant if applying `σ` to its
coefficients has the same effect as rescaling its variable by `u`: the coefficients `c` of `Tⁿ`
satisfy `σ c = uⁿ c`, so they vanish for `n ≠ 0`. -/
private theorem eq_constPoint_of_mapValue_eq_mapValue_rescale (hv : ∀ x, v (σ x) = v x)
    (hu : v u ≠ 1) {P : WithConv (H →ₐ[E] LaurentPolynomial L)}
    (hP : AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ (σ : L →ₐ[E] L)) P =
      AlgHom.mapValue ((LaurentPolynomial.rescale L u).restrictScalars E) P) :
    P = constPoint L
      (AlgHom.mapValue ((laurentEval (R := L) (1 : Lˣ)).restrictScalars E) P) := by
  have hcoeff (h : H) (n : ℤ) (hn : n ≠ 0) : (P.ofConv h).coeff n = 0 := by
    have h₁ : σ ((P.ofConv h).coeff n) = ((u ^ n : Lˣ) : L) * (P.ofConv h).coeff n := by
      simpa [LaurentPolynomial.coeff_rescale] using
        congrArg (fun Q ↦ (WithConv.ofConv Q h).coeff n) hP
    by_contra h₀
    have h₂ := congrArg v h₁
    rw [hv, map_mul, eq_comm, mul_eq_right₀ ((Valuation.ne_zero_iff v).2 h₀),
      Units.val_zpow_eq_zpow_val, map_zpow₀] at h₂
    exact hn ((zpow_eq_one_iff_right₀ zero_le hu).1 h₂)
  ext h n
  have hconst : P.ofConv h = LaurentPolynomial.C ((P.ofConv h).coeff 0) := by
    ext n
    rw [← mul_one (LaurentPolynomial.C _), LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.coeff_one]
    split_ifs with hn
    · rw [hn, mul_one]
    · rw [mul_zero, hcoeff h n hn]
  rw [constPoint_ofConv_apply, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, hconst]
  simp

/-- The heart of the rigidity argument: the point `l'(T)⁻¹ g l(T)` is constant. -/
private theorem symm_genericPoint_inv_mul_mul_eq (hv : ∀ x, v (σ x) = v x) (hu : v u ≠ 1)
    (hl : l.scalarConjCocharacter σ = l) (hl' : l'.scalarConjCocharacter σ = l')
    (hg : pointsHom L l' u * AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (σ : L →ₐ[E] L) g) =
      AlgHom.baseChangePointsMulEquiv g * pointsHom L l u) :
    ((AlgHom.baseChangePointsMulEquiv (k := E)).symm (genericPoint L l'))⁻¹ * constPoint L g *
      (AlgHom.baseChangePointsMulEquiv (k := E)).symm (genericPoint L l) = constPoint L g := by
  let e₀ := (AlgHom.baseChangePointsMulEquiv (k := E) (K := L) (A := H) (R := L)).symm
  have hg₀ : AlgHom.mapValue (σ : L →ₐ[E] L) g =
      (e₀ (pointsHom L l' u))⁻¹ * g * e₀ (pointsHom L l u) := by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq]
    simpa [e₀] using congrArg e₀ hg
  rw [eq_constPoint_of_mapValue_eq_mapValue_rescale hv hu (P := _ * _ * _) (by
    simp only [map_mul, map_inv, mapValue_rescale_symm_genericPoint, mapValue_symm_genericPoint,
      mapValue_constPoint, mapValue_rescale_constPoint, hl, hl', hg₀, e₀]
    group)]
  -- The value of a generic point at `T = 1` is trivial.
  have hm (m : L ⊗[E] H →ₐc[L] LaurentPolynomial L) :
      AlgHom.mapValue ((laurentEval (R := L) (1 : Lˣ)).restrictScalars E)
        ((AlgHom.baseChangePointsMulEquiv (k := E)).symm (genericPoint L m)) = 1 := by
    have h := congrArg e₀ (m.mapValue_laurentEval_genericPoint (A := L) 1)
    rwa [map_one, map_one, AlgHom.baseChangePointsMulEquiv_symm_mapValue] at h
  have hc : AlgHom.mapValue ((laurentEval (R := L) (1 : Lˣ)).restrictScalars E)
      (constPoint L g) = g := by
    ext h
    simp [constPoint_apply]
  simp only [map_mul, map_inv, hm, hc, inv_one, one_mul, mul_one]

/-- **Rigidity of cocharacters.** Let `l` and `l'` be cocharacters of `G_L` fixed by an
automorphism `σ` that preserves a valuation `v`, and let `v u ≠ 1`. If a point `g` satisfies
`l'(u) σ(g) = g l(u)`, then `g` conjugates `l` to `l'`. -/
theorem conjCocharacter_eq_of_mul_mapValue_eq (hv : ∀ x, v (σ x) = v x) (hu : v u ≠ 1)
    (hl : l.scalarConjCocharacter σ = l) (hl' : l'.scalarConjCocharacter σ = l')
    (hg : pointsHom L l' u * AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (σ : L →ₐ[E] L) g) =
      AlgHom.baseChangePointsMulEquiv g * pointsHom L l u) :
    l.conjCocharacter (AlgHom.baseChangePointsMulEquiv g) = l' := by
  have h := congrArg (AlgHom.baseChangePointsMulEquiv (k := E) (K := L))
    (symm_genericPoint_inv_mul_mul_eq hv hu hl hl' hg)
  apply genericPoint_injective
  rw [genericPoint_conjCocharacter, ← constPoint_mapValue_ofId, Algebra.ofId_self,
    AlgHom.mapValue_id, MonoidHom.id_apply, ← baseChangePointsMulEquiv_constPoint,
    mul_inv_eq_iff_eq_mul]
  rw [mul_assoc, map_mul, map_inv, inv_mul_eq_iff_eq_mul, MulEquiv.apply_symm_apply, map_mul,
    MulEquiv.apply_symm_apply] at h
  exact h

/-- **Rigidity of points.** Let `l` and `l'` be cocharacters of `G_L` fixed by an automorphism `σ`
that preserves a valuation `v`, and let `v u ≠ 1`. A point `g` with `l'(u) σ(g) = g l(u)` is fixed
by `σ`. -/
theorem mapValue_eq_self_of_mul_mapValue_eq (hv : ∀ x, v (σ x) = v x) (hu : v u ≠ 1)
    (hl : l.scalarConjCocharacter σ = l) (hl' : l'.scalarConjCocharacter σ = l')
    (hg : pointsHom L l' u * AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue (σ : L →ₐ[E] L) g) =
      AlgHom.baseChangePointsMulEquiv g * pointsHom L l u) :
    AlgHom.mapValue (σ : L →ₐ[E] L) g = g := by
  have h := pointsHom_conjCocharacter (A := L) l (AlgHom.baseChangePointsMulEquiv g) u
  rw [conjCocharacter_eq_of_mul_mapValue_eq hv hu hl hl' hg, Algebra.ofId_self, AlgHom.mapValue_id,
    MonoidHom.id_apply, eq_mul_inv_iff_mul_eq, ← hg] at h
  exact ((AlgHom.baseChangePointsMulEquiv (k := E)).injective (mul_left_cancel h)).symm

end Rigidity

end BialgHom
