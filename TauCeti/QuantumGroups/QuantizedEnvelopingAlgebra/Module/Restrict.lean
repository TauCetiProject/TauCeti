/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.String.Lift
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Restrict
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Restriction of modules to the algebra of a set of simple roots

Let `D` be a Cartan datum, `f : κ ↪ ι` an embedding in the index type of its simple roots, and
`U_J = U_q(D.restrict f)`, with its map `TauCeti.QuantizedEnvelopingAlgebra.ofRestrict` to
`U = U_q(D)`. A `U`-module is a `U_J`-module through this map. The torus is the same, so the weight
spaces are the same, and the modules of Kashiwara's category `O_int` restrict to modules of `O_int`.

The action of `U_J` on `M` is an instance argument, with the hypothesis that it is the action
through `U`; for `Module.compHom` along `ofRestrict` the hypothesis holds by definition.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.weightSpace_restrict`: the weight spaces do not change.
* `TauCeti.QuantizedEnvelopingAlgebra.isIntegrableAlong_restrict_iff`: integrability along a set of
  simple roots in `J` does not change.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOneWeightModule.restrict`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.restrict`,
  `TauCeti.QuantizedEnvelopingAlgebra.InOint.restrict`: type-1 weight modules, integrable modules
  and `O_int` are preserved.
* `TauCeti.QuantizedEnvelopingAlgebra.isStringDecomposition_restrict_iff`: string decompositions
  over `U_J` and over `U` agree.
* `TauCeti.QuantizedEnvelopingAlgebra.stringLift_restrict`: linear maps with prescribed values on
  strings agree over `U_J` and over `U`.
* `TauCeti.QuantizedEnvelopingAlgebra.existsUnique_restrict_irreducibleIntegrable_hom`: the map of
  `U_J`-modules `V_J(λ) → M`, `u_λ ↦ m`, for a vector `m` of a `U`-module `M` that satisfies the
  relations of `u_λ` for the simple roots in `J`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155-197, §4.6.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι κ X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  [DecidableEq κ] {D : CartanDatum ι X Y} {f : κ ↪ ι} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  [Module (QuantizedEnvelopingAlgebra (D.restrict f) q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra (D.restrict f) q) M]

/-- If `U_J` acts on `M` through `U`, then the action of `u ∈ U_J` on `M`, as a linear map, is that
of its image in `U`. -/
theorem lsmul_restrict
    (h : ∀ (u : QuantizedEnvelopingAlgebra (D.restrict f) q) (m : M),
      u • m = ofRestrict D f q u • m) (u : QuantizedEnvelopingAlgebra (D.restrict f) q) :
    Algebra.lsmul K K M u = Algebra.lsmul K K M (ofRestrict D f q u) :=
  LinearMap.ext fun m => by simp [h]

/-- The weight spaces of a `U`-module are its weight spaces as a `U_J`-module. -/
theorem weightSpace_restrict
    (h : ∀ (u : QuantizedEnvelopingAlgebra (D.restrict f) q) (m : M),
      u • m = ofRestrict D f q u • m) (lam : X) :
    weightSpace (D.restrict f) q M lam = weightSpace D q M lam := by
  ext m
  simp only [mem_weightSpace, h, ofRestrict_k, CartanDatum.restrict_pairing]

/-- The restriction of a type-1 weight module to `U_J` is a type-1 weight module. -/
theorem IsTypeOneWeightModule.restrict (hM : IsTypeOneWeightModule D q M)
    (h : ∀ (u : QuantizedEnvelopingAlgebra (D.restrict f) q) (m : M),
      u • m = ofRestrict D f q u • m) :
    IsTypeOneWeightModule (D.restrict f) q M := by
  rw [isTypeOneWeightModule_iff] at hM ⊢
  simpa only [weightSpace_restrict h] using hM

/-- A `U`-module is integrable along `S ⊆ J` as a `U_J`-module if and only if it is integrable along
the image of `S` as a `U`-module. -/
theorem isIntegrableAlong_restrict_iff
    (h : ∀ (u : QuantizedEnvelopingAlgebra (D.restrict f) q) (m : M),
      u • m = ofRestrict D f q u • m) {S : Set κ} :
    IsIntegrableAlong (D.restrict f) q M S ↔ IsIntegrableAlong D q M (f '' S) := by
  simp only [isIntegrableAlong_iff, isTypeOneWeightModule_iff, weightSpace_restrict h, h, map_pow,
    ofRestrict_e, ofRestrict_f, Set.forall_mem_image]

/-- The restriction of an integrable module to `U_J` is integrable. -/
theorem IsIntegrable.restrict (hM : IsIntegrable D q M)
    (h : ∀ (u : QuantizedEnvelopingAlgebra (D.restrict f) q) (m : M),
      u • m = ofRestrict D f q u • m) :
    IsIntegrable (D.restrict f) q M :=
  isIntegrableAlong_univ.mp ((isIntegrableAlong_restrict_iff h).mpr (hM.isIntegrableAlong _))

/-- A string decomposition over `U_J` for the index `j` and the element `x` of `U_J` is a string
decomposition over `U` for the index `f j` and the image of `x`. -/
theorem isStringDecomposition_restrict_iff
    (h : ∀ (u : QuantizedEnvelopingAlgebra (D.restrict f) q) (m : M),
      u • m = ofRestrict D f q u • m) {j : κ} {x : QuantizedEnvelopingAlgebra (D.restrict f) q}
    {mu : X} {u : M} {us : ℕ →₀ M} :
    IsStringDecomposition (D.restrict f) q j x mu u us ↔
      IsStringDecomposition D q (f j) (ofRestrict D f q x) mu u us := by
  simp only [isStringDecomposition_iff, weightSpace_restrict h, h, map_quantumDividedPower,
    ofRestrict_e, CartanDatum.restrict_root, CartanDatum.restrict_coroot,
    CartanDatum.restrict_pairing, CartanDatum.restrict_symmetrizer, Function.comp_apply]

/-- Let `U_J` act on `M` through `U`, let `M` be integrable along `f j`, and let `q` to the power
`d_(f j)` be generic. The linear map on `M` with prescribed values `G λ n u` on the vectors
`Fⱼ^(n) u` of strings is the same over `U_J` as the one over `U` for the index `f j`. -/
theorem stringLift_restrict
    (h : ∀ (u : QuantizedEnvelopingAlgebra (D.restrict f) q) (m : M),
      u • m = ofRestrict D f q u • m) {P : Type*} [AddCommMonoid P] [Module K P]
    (G : X → ℕ → M →ₗ[K] P) {j : κ} (hM : IsIntegrableAlong D q M {f j})
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer (f j)))
    (hM' : IsIntegrableAlong (D.restrict f) q M {j})
    (hgen' : IsGenericQuantumParameter (q ^ (D.restrict f).symmetrizer j)) :
    stringLift G hM' hgen' = stringLift G hM hgen := by
  refine Submodule.hom_ext_of_iSup_eq_top (isTypeOneWeightModule_iff.mp hM'.isTypeOneWeightModule)
    fun mu u hu => ?_
  obtain ⟨us, hus, -⟩ := hM'.existsUnique_isStringDecomposition_f rfl hgen' hu
  have hus' := (isStringDecomposition_restrict_iff h).mp hus
  rw [ofRestrict_f] at hus'
  rw [hus.stringLift_apply G hM' hgen', hus'.stringLift_apply G hM hgen]
  simp only [CartanDatum.restrict_root, Function.comp_apply]

/-- The restriction of a module in `O_int` to `U_J` is in `O_int`. -/
theorem InOint.restrict (hM : InOint D q M)
    (h : ∀ (u : QuantizedEnvelopingAlgebra (D.restrict f) q) (m : M),
      u • m = ofRestrict D f q u • m) :
    InOint (D.restrict f) q M :=
  .mk (hM.isIntegrable.restrict h) fun m => by
    obtain ⟨l, hl⟩ := hM.exists_list_prod_e_smul_eq_zero m
    refine ⟨l, fun w hw => ?_⟩
    have := hl (w.map f) (by simpa using hw)
    simpa only [h, map_list_prod, List.map_map, Function.comp_def, ofRestrict_e] using this

omit [IsScalarTower K (QuantizedEnvelopingAlgebra (D.restrict f) q) M] in
/-- Let `m` be a vector of weight `λ` of a `U`-module, killed by the `E_(f j)` and by the powers
`F_(f j) ^ (max(⟨λ, h_(f j)⟩, 0) + 1)`. No condition is imposed on `m` at the indices outside the
image of `f`. Then there is a unique map of `U_J`-modules `V_J(λ) → M` that sends `u_λ` to `m`. For
`M = V(λ)` and `m = u_λ` this is the map `V_J(λ) → V(λ)`. -/
theorem existsUnique_restrict_irreducibleIntegrable_hom {lam : X}
    (h : ∀ (u : QuantizedEnvelopingAlgebra (D.restrict f) q) (m : M),
      u • m = ofRestrict D f q u • m) {m : M} (hm : m ∈ weightSpace D q M lam)
    (he : ∀ j, e D q (f j) • m = 0)
    (hf : ∀ j, QuantizedEnvelopingAlgebra.f D q (f j) ^
      ((D.coweight lam (f j)).toNat + 1) • m = 0) :
    ∃! g : IrreducibleIntegrable (D.restrict f) q lam
        →ₗ[QuantizedEnvelopingAlgebra (D.restrict f) q] M,
      g (highestVector (D.restrict f) q lam) = m := by
  have : IsScalarTower K (QuantizedEnvelopingAlgebra (D.restrict f) q) M :=
    ⟨fun c u m => by rw [h, h, map_smul, smul_assoc]⟩
  exact ⟨IrreducibleIntegrable.lift m (fun y => by simpa [h] using mem_weightSpace.1 hm y)
    (fun j => by simpa [h] using he j) (fun j => by simpa [h] using hf j),
    IrreducibleIntegrable.lift_highestVector _ _ _ _,
    fun _ hg => IrreducibleIntegrable.hom_ext
      (hg.trans (IrreducibleIntegrable.lift_highestVector _ _ _ _).symm)⟩

end TauCeti.QuantizedEnvelopingAlgebra
