/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Injective.Torsion
public import TauCeti.Algebra.Module.Torsion.Free.Quotient
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.Algebra.Homology.Linear

/-!
# Extension of coefficients to a divisible torsion-free module

Let `k` be a principal ideal domain, `R` a projective `k`-module and `V` an injective torsion-free
`k`-module, such as `ℚ`, `ℝ` or `ℂ` over `k = ℤ`; these are divisible abelian groups, hence
injective (`AddCommGrpCat.injective_as_module_iff`, `AddCommGrpCat.injective_of_isDivisibleBy`).
Write `Hⁿ(X; R, M)` for the singular cohomology with chains over `R` and values in `M`. For any
`k`-module `V`, changing the values along `k → V`, `1 ↦ v`, sends a class `c ∈ Hⁿ(X; R, k)` to a
class of `Hⁿ(X; R, V)`, and these combine into the `k`-linear map

`Hⁿ(X; R, k) ⊗[k] V → Hⁿ(X; R, V)`,  `c ⊗ v ↦ c · v`

(`TopCat.singularCohomologyTensorMap`, characterized by `TopCat.singularCohomologyTensorMap_tmul`).
For `V` injective and torsion-free as above, this file shows that it is bijective when `Hₙ(X; R)`
and, for `n = j + 1`, `Hⱼ(X; R)` are finitely generated
(`TopCat.singularCohomologyTensorMap_bijective`). For `k = R = ℤ` and `V = ℝ` this is the classical
identification `Hⁿ(X; ℤ) ⊗ ℝ = Hⁿ(X; ℝ)` of real cohomology computed from integral chains, through
which integral classes are read in real cohomology. Its compatibility with cup products and cup
pairings is in `TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Cup`.

**The proof.** Since `V` is injective, the Kronecker map identifies `Hⁿ(X; R, V)` with
`Hom(Hₙ(X; R), V)` (`TopCat.singularKronecker_bijective`). On the other side:

* the Kronecker map `Hⁿ(X; R, k) → Hom(Hₙ(X; R), k)` is onto
  (`TopCat.singularKronecker_surjective`), and its kernel, the image of `Ext¹(Hⱼ(X; R), k)`
  (`TopCat.exact_singularExtToCohomology_singularKronecker`), is torsion
  (`TopCat.exists_smul_eq_zero_of_singularKronecker_eq_zero`): for finitely generated
  `Hⱼ(X; R)`, multiplication by some nonzero `a` factors through the free module
  `Hⱼ(X; R) ⧸ torsion` (`TauCeti.exists_comp_mkQ_torsion_eq_smul`), so `a` annihilates that
  `Ext¹`. An injective module over a domain is divisible, tensoring with a divisible module kills
  torsion, and tensoring is right exact, so the Kronecker map becomes bijective after `⊗ V`
  (`TopCat.singularKroneckerDual_rTensor_bijective`);
* `Hom(Hₙ(X; R), k) ⊗ V → Hom(Hₙ(X; R), V)` is bijective for finitely generated `Hₙ(X; R)` and
  torsion-free `V` (`TauCeti.dualTensorHom_bijective_of_isTorsionFree`).

After the Kronecker equivalence, the map is this composite
(`TopCat.singularKroneckerEquiv_comp_singularCohomologyTensorMap`), by the naturality of the
Kronecker map in the values (`TopCat.singularKronecker_coefficient_naturality`). Without finite
generation the map need not be bijective: for `X` a discrete countably infinite space,
`H⁰(X; ℤ) ⊗ ℚ = ℤ^ℕ ⊗ ℚ` is smaller than `H⁰(X; ℚ) = ℚ^ℕ`.

## Main definitions

* `TopCat.singularCohomologyTensorMap`: the map `Hⁿ(X; R, k) ⊗[k] V →ₗ[k] Hⁿ(X; R, V)`.
* `TopCat.singularCohomologyTensorEquiv`: the same map as a `k`-linear equivalence, under the
  finite generation hypotheses.

## Main results

* `TopCat.singularCohomologyTensorMap_tmul`: `c ⊗ v` goes to the change of values of `c` along
  `1 ↦ v`.
* `TopCat.singularCohomologyTensorMap_naturality`: naturality in the space `X`; likewise
  `TopCat.singularCohomologyTensorEquiv_naturality`.
* `TopCat.singularKroneckerEquiv_comp_singularCohomologyTensorMap`: for injective `V`, the map
  read through the Kronecker equivalence is the Kronecker map followed by `dualTensorHom`.
* `TopCat.singularCohomologyTensorMap_bijective`: the map is bijective when `Hₙ(X; R)` and, for
  `n = j + 1`, `Hⱼ(X; R)` are finitely generated.
* `TopCat.singularKroneckerDual_rTensor_bijective`: under the same hypothesis on `Hⱼ(X; R)`, the
  Kronecker map `Hⁿ(X; R, k) → Dual k (Hₙ(X; R))` becomes bijective after `⊗ V`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2 and Corollary 3.3.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Module TensorProduct

universe w

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w}) (R V : ModuleCat.{w} k)

/-- The Kronecker map of singular cohomology with values in `k`, read as a map into the dual
`Dual k (Hₙ(X; R))` of singular homology. -/
def singularKroneckerDual (n : ℕ) :
    X.singularCohomology R k (ModuleCat.of k k) n →ₗ[k]
      Dual k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X) :=
  ModuleCat.homLinearEquiv.toLinearMap ∘ₗ X.singularKronecker k n

/-- `TopCat.singularKroneckerDual` evaluates as the Kronecker map. -/
@[simp]
theorem singularKroneckerDual_apply (n : ℕ) (c : X.singularCohomology R k (ModuleCat.of k k) n) :
    X.singularKroneckerDual R n c = (X.singularKronecker k n c).hom :=
  (rfl)

/-- **Extension of coefficients** `Hⁿ(X; R, k) ⊗[k] V →ₗ[k] Hⁿ(X; R, V)`: it sends `c ⊗ v` to the
change of values of `c` along `k → V`, `1 ↦ v` (`TopCat.singularCohomologyTensorMap_tmul`). -/
def singularCohomologyTensorMap (n : ℕ) :
    X.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V →ₗ[k] X.singularCohomology R k V n :=
  TensorProduct.lift <| LinearMap.flip <|
    { toFun v := (HomologicalComplex.homologyMap (((toSSet.obj X).chainComplex R).linearYonedaObjMap
        k (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v))) n).hom
      map_add' v w := by
        rw [LinearMap.toSpanSingleton_add, ModuleCat.ofHom_add, ChainComplex.linearYonedaObjMap_add,
          HomologicalComplex.homologyMap_add, ModuleCat.hom_add]
      map_smul' a v := by
        have : ModuleCat.ofHom (LinearMap.toSpanSingleton k V (a • v)) =
            a • ModuleCat.ofHom (LinearMap.toSpanSingleton k V v) := by
          ext
          simp
        rw [this, ChainComplex.linearYonedaObjMap_smul, HomologicalComplex.homologyMap_smul,
          ModuleCat.hom_smul, RingHom.id_apply] }

/-- **`TopCat.singularCohomologyTensorMap` changes the values**: it sends `c ⊗ v` to the image of
`c` under the change of values along `k → V`, `1 ↦ v`. -/
@[simp]
theorem singularCohomologyTensorMap_tmul (n : ℕ)
    (c : X.singularCohomology R k (ModuleCat.of k k) n) (v : V) :
    X.singularCohomologyTensorMap R V n (c ⊗ₜ v) =
      HomologicalComplex.homologyMap (((toSSet.obj X).chainComplex R).linearYonedaObjMap k
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v))) n c :=
  (rfl)

/-- **Naturality of `TopCat.singularCohomologyTensorMap` in the space**: for `f : X ⟶ Y`, extension
of coefficients commutes with the pullbacks `f^*` on `Hⁿ(-; R, k) ⊗[k] V` and on `Hⁿ(-; R, V)`. -/
theorem singularCohomologyTensorMap_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (x : Y.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V) :
    X.singularCohomologyTensorMap R V n ((TopCat.singularCohomologyMap f n).hom.rTensor V x) =
      TopCat.singularCohomologyMap f n (Y.singularCohomologyTensorMap R V n x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c v =>
    -- Postcomposition with `1 ↦ v` commutes with precomposition with the chain map of `f`.
    have hc : singularCochainComplexMap f ≫ ((toSSet.obj X).chainComplex R).linearYonedaObjMap k
          (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)) =
        ((toSSet.obj Y).chainComplex R).linearYonedaObjMap k
          (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)) ≫ singularCochainComplexMap f :=
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
        (SSet.chainComplexMap (toSSet.map f) R) _).symm
    rw [LinearMap.rTensor_tmul, singularCohomologyTensorMap_tmul, singularCohomologyTensorMap_tmul,
      ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hc]

/-- For injective `V`, the Kronecker map turns `TopCat.singularCohomologyTensorMap` into the
composite of the Kronecker map `Hⁿ(X; R, k) ⊗ V → Dual k (Hₙ(X; R)) ⊗ V` and of `dualTensorHom`
into `Hom(Hₙ(X; R), V)`, by the naturality of the Kronecker map in the values. -/
theorem singularKroneckerEquiv_comp_singularCohomologyTensorMap [Injective V] (n : ℕ) :
    (X.singularKroneckerEquiv (R := R) (M := V) k n).toLinearMap ∘ₗ
        X.singularCohomologyTensorMap R V n =
      (ModuleCat.homLinearEquiv (S := k)).symm.toLinearMap ∘ₗ
        dualTensorHom k _ V ∘ₗ (X.singularKroneckerDual R n).rTensor V := by
  refine TensorProduct.ext' fun c v ↦ ?_
  ext x
  simp [singularKronecker_coefficient_naturality, ModuleCat.homLinearEquiv_symm_apply]

variable [IsDomain k] [IsPrincipalIdealRing k] [Module.Projective k R]

/-- **The kernel of the Kronecker map is torsion** when `Hⱼ(X; R)` is finitely generated: in
degree `j + 1`, every class of `Hʲ⁺¹(X; R, k)` evaluating to zero on homology is killed by a
nonzero scalar. -/
theorem exists_smul_eq_zero_of_singularKronecker_eq_zero (j : ℕ)
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X)]
    {c : X.singularCohomology R k (ModuleCat.of k k) (j + 1)}
    (hc : X.singularKronecker k (j + 1) c = 0) : ∃ a : k, a ≠ 0 ∧ a • c = 0 := by
  obtain ⟨a, ha, g, hg⟩ := TauCeti.exists_comp_mkQ_torsion_eq_smul (R := k)
    (M := ((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X)
  rw [singularKronecker_def] at hc
  refine ⟨a, nonZeroDivisors.ne_zero ha, TauCeti.ChainComplex.smul_eq_zero_of_kronecker_eq_zero
    (X := (toSSet.obj X).chainComplex R) (j := j) rfl (ModuleCat.ofHom (Submodule.mkQ
      (Submodule.torsion k (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X))))
    (ModuleCat.ofHom g) ?_ hc⟩
  ext x
  exact congr($hg x)

/-- **The Kronecker map becomes bijective after tensoring with a divisible module.** For an
injective `V` (hence divisible) and `Hⱼ(X; R)` finitely generated when `n = j + 1`, the map
`Hⁿ(X; R, k) ⊗ V → Dual k (Hₙ(X; R)) ⊗ V` induced by the Kronecker map is bijective: the Kronecker
map is onto, and its kernel is torsion, which `⊗ V` kills. -/
theorem singularKroneckerDual_rTensor_bijective [Injective V] (n : ℕ)
    (hfin : ∀ j, j + 1 = n →
      Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X)) :
    Function.Bijective ((X.singularKroneckerDual R n).rTensor V) := by
  have hsurj : Function.Surjective (X.singularKroneckerDual R n) := fun φ ↦ by
    obtain ⟨c, hc⟩ := X.singularKronecker_surjective R (ModuleCat.of k k) n (ModuleCat.ofHom φ)
    exact ⟨c, (X.singularKroneckerDual_apply R n c).trans
      ((congrArg ModuleCat.Hom.hom hc).trans (ModuleCat.hom_ofHom φ))⟩
  refine ⟨?_, LinearMap.rTensor_surjective V hsurj⟩
  -- By right exactness, the kernel of `K ⊗ V` is the image of `ker K ⊗ V`, which vanishes.
  have hzero : (LinearMap.ker (X.singularKroneckerDual R n)).subtype.rTensor V = 0 := by
    refine TensorProduct.ext' fun c v ↦ ?_
    have hc : X.singularKronecker k n c.val = 0 :=
      ModuleCat.hom_injective <| by
        rw [ModuleCat.hom_zero, ← singularKroneckerDual_apply]
        exact LinearMap.mem_ker.1 c.property
    obtain _ | j := n
    · obtain rfl : c = 0 := Subtype.ext
        ((X.singularKronecker_bijective_zero (R := R) (M := ModuleCat.of k k) k).1
          (hc.trans (map_zero _).symm))
      simp
    have := hfin j rfl
    obtain ⟨a, ha, hac⟩ := X.exists_smul_eq_zero_of_singularKronecker_eq_zero R j hc
    obtain ⟨w, rfl⟩ := ModuleCat.surjective_smul_of_injective
      (mem_nonZeroDivisors_of_ne_zero ha) V v
    simp [tmul_smul, smul_tmul', hac]
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (rTensor_exact V (LinearMap.exact_subtype_ker_map _) hsurj x).1 hx
  rw [hzero, LinearMap.zero_apply]

variable [Injective V]

/-- **Universal coefficients with divisible torsion-free values**: for a principal ideal domain
`k`, a projective `k`-module `R` and an injective torsion-free `k`-module `V`, extension of
coefficients `Hⁿ(X; R, k) ⊗[k] V → Hⁿ(X; R, V)` is bijective when `Hₙ(X; R)` and, for `n = j + 1`,
`Hⱼ(X; R)` are finitely generated. For `k = R = ℤ` and `V = ℝ` this is `Hⁿ(X; ℤ) ⊗ ℝ = Hⁿ(X; ℝ)`. -/
theorem singularCohomologyTensorMap_bijective [Module.IsTorsionFree k V] (n : ℕ)
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]
    (hfin : ∀ j, j + 1 = n →
      Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X)) :
    Function.Bijective (X.singularCohomologyTensorMap R V n) := by
  rw [← (X.singularKroneckerEquiv (R := R) (M := V) k n).bijective.of_comp_iff',
    ← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp,
    singularKroneckerEquiv_comp_singularCohomologyTensorMap]
  exact (ModuleCat.homLinearEquiv (S := k)).symm.bijective.comp <|
    TauCeti.dualTensorHom_bijective_of_isTorsionFree.comp <|
      X.singularKroneckerDual_rTensor_bijective R V n hfin

/-- **Universal coefficients with divisible torsion-free values**, as a `k`-linear equivalence
`Hⁿ(X; R, k) ⊗[k] V ≃ₗ[k] Hⁿ(X; R, V)` given by `TopCat.singularCohomologyTensorMap`. -/
def singularCohomologyTensorEquiv [Module.IsTorsionFree k V] (n : ℕ)
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]
    (hfin : ∀ j, j + 1 = n →
      Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X)) :
    X.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V ≃ₗ[k] X.singularCohomology R k V n :=
  LinearEquiv.ofBijective _ (X.singularCohomologyTensorMap_bijective R V n hfin)

/-- The equivalence `TopCat.singularCohomologyTensorEquiv` is
`TopCat.singularCohomologyTensorMap`. -/
@[simp]
theorem singularCohomologyTensorEquiv_apply [Module.IsTorsionFree k V] (n : ℕ)
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]
    (hfin : ∀ j, j + 1 = n →
      Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X))
    (x : X.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V) :
    X.singularCohomologyTensorEquiv R V n hfin x = X.singularCohomologyTensorMap R V n x :=
  (rfl)

/-- **Naturality of `TopCat.singularCohomologyTensorEquiv` in the space**: for `f : X ⟶ Y`, the
equivalence commutes with the pullbacks `f^*`. -/
theorem singularCohomologyTensorEquiv_naturality [Module.IsTorsionFree k V] {X Y : TopCat.{w}}
    (f : X ⟶ Y) (n : ℕ)
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj X)]
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj R).obj Y)]
    (hfinX : ∀ j, j + 1 = n →
      Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj X))
    (hfinY : ∀ j, j + 1 = n →
      Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) j).obj R).obj Y))
    (x : Y.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V) :
    X.singularCohomologyTensorEquiv R V n hfinX
        ((TopCat.singularCohomologyMap f n).hom.rTensor V x) =
      TopCat.singularCohomologyMap f n (Y.singularCohomologyTensorEquiv R V n hfinY x) :=
  singularCohomologyTensorMap_naturality R V f n x

end TopCat
