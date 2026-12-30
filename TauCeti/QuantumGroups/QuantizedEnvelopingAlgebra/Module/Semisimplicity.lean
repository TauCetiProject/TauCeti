/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable

import Mathlib.Data.Finsupp.Interval
import TauCeti.Algebra.Group.Action.List
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CategoryO.Multiplicity
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CompleteReducibility
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Restrict

/-!
# Modules in `O_int` with finite weight multiplicities are semisimple

Let `U` be the quantized enveloping algebra of a Cartan datum of any symmetrizable type, at a
generic parameter `q`. If there are finitely many simple roots, every module in `O_int` is
semisimple (`InOint.isSemisimpleModule`). For infinitely many this fails. We prove that a module `M`
in `O_int` with finite-dimensional weight spaces is semisimple, for any set of simple roots.

By `IsIntegrable.isSemisimpleModule_of_isPositiveLocallyFinite` it is enough that every vector `m`
is killed by all but finitely many components of the positive half. We can take `m` of weight `μ`.

* Let `y = E_(i₁) ⋯ E_(iₙ) m ≠ 0`, and let `J = {i₁, …, iₙ}`. As a module over the algebra `U_J` of
  the simple roots in `J`, `M` lies in `O_int`, and it is semisimple because `J` is finite. So there
  is a `U_J`-linear projection `p` of `M` onto `U_J y`. Since `E_(i₁) ⋯ E_(iₙ) p(m) = p(y) = y`,
  the vector `p(m)` is a nonzero vector of weight `μ` in `U y`.
* If a component of the positive half of degree `γ` does not kill `m`, then some word of degree
  `γ' ≥ γ` in the `Eᵢ` sends `m` to a nonzero vector `y` killed by every `Eᵢ`. Then `U y` is a copy
  of `V(μ + γ')`, and by the first step it has the weight `μ`.
* So it is enough that `M` contains `V(ν)` for only finitely many `ν` such that `μ` is a weight of
  `V(ν)`. This holds if `M_μ` is finite-dimensional, because the sum of these `V(ν)` is direct.

The finite set `J` depends on the word, and nothing has to be compatible for different `J`.

In the example of a module in `O_int` that is not semisimple, in `Module/CompleteReducibility.lean`,
the simple roots are pairwise orthogonal, and `M` contains `V(αᵢ)` for infinitely many `i`. The
first two steps hold, but every `V(αᵢ)` has the weight `0`, so the last one fails. The spaces of
highest-weight vectors of a given weight have dimension at most one in this example, so it is not
enough that these are finite-dimensional.

## Main results

All names are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

* `InOint.isPositiveLocallyFinite_of_finite`: the positive half acts locally finitely on `M` in
  `O_int` if, for every `μ`, there are finitely many `ν` such that `V(ν)` has the weight `μ` and a
  nonzero map to `M`.
* `InOint.isPositiveLocallyFinite_of_finiteDimensional_weightSpace`,
  `InOint.isSemisimpleModule_of_finiteDimensional_weightSpace`: if `M` in `O_int` has
  finite-dimensional weight spaces, then the positive half acts locally finitely on `M`, and `M` is
  semisimple.
* `InOint.exists_linearEquiv_directSum_of_finiteDimensional_weightSpace`: then `M` is a direct sum
  of modules `V(λ)` with `λ` dominant.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §1.3.
* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*, Theorem 5.6,
  arXiv:1506.00826.
-/

public section

open DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

local notation "U" => QuantizedEnvelopingAlgebra D q

local notation "V" => IrreducibleIntegrable D q

/-- If a word in the `Eᵢ` sends a vector `m` of weight `μ` in a module in `O_int` to `y ≠ 0`, then
`U y` contains a nonzero vector of weight `μ`. -/
private theorem exists_smul_list_prod_e_smul_ne_zero (hM : InOint D q M)
    (hq : IsGenericQuantumParameter q) {mu : X} {m : M} (hm : m ∈ weightSpace D q M mu)
    {w : List ι} (hw : (w.map (e D q)).prod • m ≠ 0) :
    ∃ u : U, u • (w.map (e D q)).prod • m ∈ weightSpace D q M mu ∧
      u • (w.map (e D q)).prod • m ≠ 0 := by
  -- Restrict to the finite set `J` of the letters of `w`.
  obtain ⟨J, hJ⟩ : ∃ J : Finset ι, ∀ i ∈ w, i ∈ J := ⟨w.toFinset, by simp⟩
  let f : J ↪ ι := .subtype _
  lift w to List J using hJ
  let _ : Module (QuantizedEnvelopingAlgebra (D.restrict f) q) M :=
    Module.compHom M (ofRestrict D f q).toRingHom
  have h (u : QuantizedEnvelopingAlgebra (D.restrict f) q) (m : M) :
      u • m = ofRestrict D f q u • m := rfl
  have : IsScalarTower K (QuantizedEnvelopingAlgebra (D.restrict f) q) M :=
    ⟨fun c u m => by rw [h, h, map_smul, smul_assoc]⟩
  have := (hM.restrict h).isSemisimpleModule hq
  have hy : ((w.map (↑)).map (e D q)).prod • m = (w.map (e (D.restrict f) q)).prod • m := by
    simp [h, map_list_prod, Function.comp_def, f]
  rw [hy] at hw ⊢
  set x := (w.map (e (D.restrict f) q)).prod
  -- Project `M` onto the `U_J`-submodule generated by `y = x m`.
  obtain ⟨C, hC⟩ := exists_isCompl
    (Submodule.span (QuantizedEnvelopingAlgebra (D.restrict f) q) {x • m})
  let p := Submodule.projection _ _ hC
  have hp : p (x • m) = x • m :=
    Submodule.projection_apply_left hC ⟨x • m, Submodule.mem_span_singleton_self _⟩
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp (Submodule.projection_apply_mem hC m)
  refine ⟨ofRestrict D f q u, ?_⟩
  rw [← h, hu]
  refine ⟨weightSpace_restrict h mu ▸ map_mem_weightSpace p (weightSpace_restrict h mu ▸ hm),
    fun h0 => hw ?_⟩
  rw [← hp, map_smul, h0, smul_zero]

/-- **Local finiteness from the weights of the simple submodules**: let `q` be generic and `M` a
module in `O_int`. Suppose that for every weight `μ` there are only finitely many `ν` such that
`V(ν)` has the weight `μ` and a nonzero map to `M`. Then the positive half acts locally finitely on
`M`. The set of simple roots and the multiplicities of the `V(ν)` in `M` can be infinite. -/
theorem InOint.isPositiveLocallyFinite_of_finite (hM : InOint D q M)
    (hq : IsGenericQuantumParameter q)
    (hfin : ∀ mu, {nu | weightSpace D q (V nu) mu ≠ ⊥ ∧ ∃ g : V nu →ₗ[U] M, g ≠ 0}.Finite) :
    IsPositiveLocallyFinite D q M := by
  have hgen (i : ι) := hq.pow (D.symmetrizer_pos i)
  refine isPositiveLocallyFinite_of_span_eq_top (S := ⋃ mu, weightSpace D q M mu)
    ((Submodule.iSup_eq_span _).symm.trans
      (isTypeOneWeightModule_iff.mp hM.isIntegrable.isTypeOneWeightModule)) fun m hm => ?_
  obtain ⟨mu, hm⟩ := Set.mem_iUnion.mp hm
  -- Every degree in question is at most a degree `γ` such that `μ + γ` is in the finite set.
  refine (((hfin mu).preimage (f := fun γ => mu + D.degreeWeight γ) fun _ _ _ _ h =>
    D.degreeWeight_injective (add_left_cancel h)).biUnion fun γ _ => Set.finite_Iic γ).subset ?_
  rintro γ ⟨x, hx, hxm⟩
  obtain ⟨w, hw, hwm⟩ : ∃ w : List ι, (w.map fun i => Finsupp.single i 1).sum = γ ∧
      (w.map (e D q)).prod • m ≠ 0 := by
    by_contra! h
    exact hxm ((Submodule.mem_bot K).mp (positiveHalf_smul_mem_of_forall_words
      (fun w hw => (Submodule.mem_bot K).mpr (h w hw)) hx))
  obtain ⟨w', hy0, hy⟩ := exists_list_prod_smul_ne_zero_and_forall_smul_eq_zero (e D q) hwm
    (hM.exists_list_prod_e_smul_eq_zero _)
  rw [← mul_smul, ← List.prod_append, ← List.map_append] at hy0
  replace hy (i : ι) : e D q i • ((w' ++ w).map (e D q)).prod • m = 0 := by
    rw [List.map_append, List.prod_append, mul_smul, hy]
  obtain ⟨u, hu, hu0⟩ := exists_smul_list_prod_e_smul_ne_zero hM hq hm hy0
  refine Set.mem_biUnion (x := ((w' ++ w).map fun i => Finsupp.single i 1).sum) ?_ ?_
  · have hwt : mu + D.degreeWeight ((w' ++ w).map fun i => Finsupp.single i 1).sum =
        mu + ((w' ++ w).map D.root).sum := by
      simp [map_list_sum, Function.comp_def]
    have hy1 := list_prod_e_smul_mem_weightSpace hm (w' ++ w)
    rw [← hwt] at hy1
    -- `U y` is the image of an injective map `g` from `V(μ + γ)`.
    obtain ⟨g, hg, -⟩ := hM.isIntegrable.existsUnique_irreducibleIntegrable_hom hgen hy1 hy
    have hg0 : g ≠ 0 := fun h => hy0 (by rw [← hg, h, LinearMap.zero_apply])
    have := isSimpleModule_irreducibleIntegrable hq (hM.isIntegrable.isDominant hgen hy1 hy hy0)
    rw [← hg, ← map_smul] at hu hu0
    refine ⟨(Submodule.ne_bot_iff _).mpr ⟨u • highestVector D q _, ?_, fun h => ?_⟩, g, hg0⟩
    swap
    · exact hu0 (by rw [h, map_zero])
    rw [← g.comap_weightSpace_of_injective (g.injective_of_ne_zero hg0)]
    exact hu
  · simp [← hw]

/-- For generic `q`, let `M` be an integrable module and `M_μ` finite-dimensional. Then there are
only finitely many `ν` such that `V(ν)` has the weight `μ` and a nonzero map to `M`. -/
private theorem finite_setOf_exists_linearMap_ne_zero (hq : IsGenericQuantumParameter q) (mu : X)
    [FiniteDimensional K (weightSpace D q M mu)] :
    {nu | weightSpace D q (V nu) mu ≠ ⊥ ∧ ∃ g : V nu →ₗ[U] M, g ≠ 0}.Finite := by
  classical
  set S := {nu | weightSpace D q (V nu) mu ≠ ⊥ ∧ ∃ g : V nu →ₗ[U] M, g ≠ 0}
  choose g hg using fun nu : S => nu.property.2
  -- The images of the highest vectors have different weights, so the sum of the `V(ν)` is direct.
  have hinj := IrreducibleIntegrable.toModule_injective hq (g := g) <|
    ((iSupIndep_weightSpace hq).comp Subtype.val_injective).linearIndependent _
      (fun nu => map_mem_weightSpace (g nu) highestVector_mem_weightSpace) fun nu h =>
        hg nu (IrreducibleIntegrable.hom_ext (by rw [h, LinearMap.zero_apply]))
  let N := LinearMap.range (toModule U S M g)
  have : FiniteDimensional K (weightSpace D q N mu) := by
    rw [← N.subtype.comap_weightSpace_of_injective N.subtype_injective mu]
    exact Module.Finite.of_injective
      ((N.subtype.restrictScalars K).restrict (q := weightSpace D q M mu) fun _ h => h)
      fun x y h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h')
  have h : {nu : S | weightSpace D q (V (nu : X)) mu ≠ ⊥}.Finite :=
    (LinearEquiv.ofInjective _ hinj).symm.finite_setOf_weightSpace_ne_bot mu
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp (h.subset fun nu _ => nu.property.1))

/-- For generic `q`, the positive half acts locally finitely on a module in `O_int` with
finite-dimensional weight spaces. The set of simple roots can be infinite. -/
theorem InOint.isPositiveLocallyFinite_of_finiteDimensional_weightSpace (hM : InOint D q M)
    (hq : IsGenericQuantumParameter q) [∀ mu, FiniteDimensional K (weightSpace D q M mu)] :
    IsPositiveLocallyFinite D q M :=
  hM.isPositiveLocallyFinite_of_finite hq fun mu => finite_setOf_exists_linearMap_ne_zero hq mu

/-- **Complete reducibility for finite weight multiplicities**: for generic `q`, a module in `O_int`
with finite-dimensional weight spaces is semisimple. The set of simple roots can be infinite; if it
is finite, the weight spaces can be infinite-dimensional, by `InOint.isSemisimpleModule`. -/
theorem InOint.isSemisimpleModule_of_finiteDimensional_weightSpace (hM : InOint D q M)
    (hq : IsGenericQuantumParameter q) [∀ mu, FiniteDimensional K (weightSpace D q M mu)] :
    IsSemisimpleModule U M :=
  hM.isIntegrable.isSemisimpleModule_of_isPositiveLocallyFinite hq
    (hM.isPositiveLocallyFinite_of_finiteDimensional_weightSpace hq)

/-- For generic `q`, a module in `O_int` with finite-dimensional weight spaces is a direct sum of
modules `V(λ)` with `λ` dominant. The set of simple roots can be infinite. -/
theorem InOint.exists_linearEquiv_directSum_of_finiteDimensional_weightSpace (hM : InOint D q M)
    (hq : IsGenericQuantumParameter q) [∀ mu, FiniteDimensional K (weightSpace D q M mu)] :
    ∃ (s : Set M) (wt : s → X), (∀ k, D.IsDominant (wt k)) ∧
      Nonempty (M ≃ₗ[U] ⨁ k, V (wt k)) :=
  have := hM.isSemisimpleModule_of_finiteDimensional_weightSpace hq
  hM.exists_linearEquiv_directSum_of_isSemisimpleModule hq

end TauCeti.QuantizedEnvelopingAlgebra
