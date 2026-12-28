/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Chain
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Hom
public import TauCeti.LinearAlgebra.End.Preserving
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Periodicity
import TauCeti.RingTheory.TensorProduct.AlgEquiv

/-!
# The order of endomorphisms of a chain of lattices

Let `(B, V, O_B, 𝓛)` be an EL datum over a ring `O` with fraction field `K`. The `B`-linear
endomorphisms of `V` which map every lattice `Λ ∈ 𝓛` into itself form an `O`-subalgebra of
`End_B(V)`. This file identifies it with the algebra of endomorphisms of the periodic system
`Λ ↦ Λ`: a compatible family of `O_B`-linear endomorphisms of the lattices extends uniquely to a
`B`-linear endomorphism of `V`, because every lattice spans `V` over `K` and `O_B` spans `B`.

Over a discrete valuation ring the subalgebra is a finite free module, and it is an order in
`End_B(V)`: a suitable multiple of a given endomorphism maps `Λ₀` into `p Λ₀`, for a lattice
`Λ₀ ∈ 𝓛` and a prime element `p` of `O`, and it then preserves every lattice of the chain. The units
of the order are the elements of `GL_B(V)` which map every lattice of the chain onto itself.

## Main definitions

* `TauCeti.ELDatum.endOrder D`: the `B`-linear endomorphisms of `V` preserving the lattices.
* `TauCeti.ELDatum.endOrderEquiv D`: the isomorphism from this algebra to the algebra of
  endomorphisms of the periodic system `Λ ↦ Λ`.

## Main results

* `TauCeti.ELDatum.finite_endOrder`, `TauCeti.ELDatum.free_endOrder`: the algebra is finite over a
  noetherian ring, and free over a principal ideal domain.
* `TauCeti.ELDatum.isOrder_endOrder`, `TauCeti.ELDatum.endOrderBaseChangeEquiv`: it is an order in
  `End_B(V)`, so its generic fibre is `End_B(V)`.
* `TauCeti.ELDatum.mem_units_endOrder_iff`: a `B`-linear automorphism of `V` is a unit of the order
  if and only if it maps every lattice onto itself.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, 3.2 and Appendix to Chapter 3.
-/

public section

open IsLocalRing TauCeti.IntegralOrder TensorProduct

namespace TauCeti.ELDatum

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] (D : ELDatum O K B V)

/-- The `O`-algebra of `B`-linear endomorphisms of `V` which map every lattice of an EL datum into
itself. -/
def endOrder : Subalgebra O (Module.End B V) :=
  ⨅ Λ : D.Lattice, Λ.toSubmodule.endPreserving B

variable {D}

@[simp]
theorem mem_endOrder_iff {f : Module.End B V} :
    f ∈ D.endOrder ↔ ∀ Λ : D.Lattice, ∀ v ∈ Λ.toSubmodule, f v ∈ Λ.toSubmodule := by
  simp [endOrder, Algebra.mem_iInf]

variable (D)

/-- An endomorphism of `V` which preserves the lattices of an EL datum, as an endomorphism of the
periodic system `Λ ↦ Λ`. -/
def endOrderToHom : D.endOrder →ₐ[O] D.latticeSystem.Hom D.latticeSystem :=
  -- The module `D.latticeSystem.obj Λ` is `Λ.toSubmodule` by definition, so the equations below are
  -- equations between vectors of `V`.
  .ofLinearMap
    { toFun f :=
        { hom Λ :=
            { toLinearMap := (f.val.restrictScalars O).restrict (mem_endOrder_iff.1 f.property Λ)
              isIntertwining' a := LinearMap.ext fun v ↦ Subtype.ext <|
                f.val.map_smul (a : B) (v : Λ.toSubmodule).val }
          hom_map b Λ Λ' h v := Subtype.ext <|
            f.val.map_smul ((b : Bˣ) : B) (v : Λ.toSubmodule).val }
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl }
    (by ext; rfl) fun _ _ ↦ by ext; rfl

@[simp]
theorem coe_endOrderToHom_hom (f : D.endOrder) (Λ : D.Lattice) (v : Λ.toSubmodule) :
    ((D.endOrderToHom f).hom Λ v : Λ.toSubmodule).val = f.val v :=
  (rfl)

section FractionRing

/- In this section `D.latticeSystem.obj Λ` is `Λ.toSubmodule` by definition. The proofs regard
vectors of the one as vectors of the other by type ascriptions, and compose equations between such
vectors instead of rewriting them. -/
variable [IsFractionRing O K]

/-- A `B`-linear endomorphism of `V` which preserves the lattices is determined by its component at
one lattice. -/
theorem endOrderToHom_hom_injective (Λ : D.Lattice) :
    Function.Injective fun f ↦ (D.endOrderToHom f).hom Λ := fun _ _ h ↦ by
  have := IsDomain.of_faithfulSMul O K
  have := Module.IsTorsionFree.trans_faithfulSMul O K V
  exact Subtype.ext <| LinearMap.restrictScalars_injective O <|
    Λ.toSubmodule.linearMap_ext_of_span_eq_top K Submodule.IsFullLattice.span_eq_top fun v hv ↦
      congrArg Subtype.val (congr($h (⟨v, hv⟩ : Λ.toSubmodule)) : (_ : Λ.toSubmodule) = _)

theorem endOrderToHom_injective : Function.Injective D.endOrderToHom := by
  obtain ⟨Λ⟩ := (inferInstance : Nonempty D.Lattice)
  exact fun _ _ h ↦ D.endOrderToHom_hom_injective Λ congr(($h).hom Λ)

omit [IsFractionRing O K] in
/-- The components of an endomorphism of the system `Λ ↦ Λ` agree on the intersection of two
lattices. -/
private theorem latticeSystem_hom_congr (φ : D.latticeSystem.Hom D.latticeSystem) {Λ Λ' : D.Lattice}
    {v : V} (h : v ∈ Λ.toSubmodule) (h' : v ∈ Λ'.toSubmodule) :
    (φ.hom Λ (⟨v, h⟩ : Λ.toSubmodule) : Λ.toSubmodule).val =
      (φ.hom Λ' (⟨v, h'⟩ : Λ'.toSubmodule) : Λ'.toSubmodule).val := by
  wlog hle : Λ ≤ Λ' generalizing Λ Λ'
  · exact (this h' h (le_of_not_ge hle)).symm
  -- the transition maps are the inclusions
  calc _ = (D.latticeSystem.transition hle (φ.hom Λ (⟨v, h⟩ : Λ.toSubmodule)) :
          Λ'.toSubmodule).val := (congrArg Subtype.val (D.latticeSystem_transition hle _)).symm
    _ = (φ.hom Λ' (D.latticeSystem.transition hle (⟨v, h⟩ : Λ.toSubmodule)) :
          Λ'.toSubmodule).val := (congrArg Subtype.val (φ.hom_transition hle _)).symm
    _ = _ := congrArg (fun w ↦ (φ.hom Λ' w : Λ'.toSubmodule).val)
          (D.latticeSystem_transition hle ⟨v, h⟩)

theorem endOrderToHom_surjective : Function.Surjective D.endOrderToHom := fun φ ↦ by
  obtain ⟨Λ₀⟩ := (inferInstance : Nonempty D.Lattice)
  have := IsDomain.of_faithfulSMul O K
  have := Module.IsTorsionFree.trans_faithfulSMul O K V
  -- extend the component at `Λ₀` to an `O`-linear endomorphism of `V`
  have := Λ₀.toSubmodule.isLocalizedModule_subtype_of_span_eq_top (F := K) (nonZeroDivisors O)
    Submodule.IsFullLattice.span_eq_top
  let F : V →ₗ[O] V := IsLocalizedModule.lift (nonZeroDivisors O) Λ₀.toSubmodule.subtype
    (Λ₀.toSubmodule.subtype ∘ₗ (φ.hom Λ₀).toLinearMap)
    (IsLocalizedModule.map_units Λ₀.toSubmodule.subtype)
  have hF₀ (v : V) (h : v ∈ Λ₀.toSubmodule) :
      F v = (φ.hom Λ₀ (⟨v, h⟩ : Λ₀.toSubmodule) : Λ₀.toSubmodule).val :=
    IsLocalizedModule.lift_apply (nonZeroDivisors O) Λ₀.toSubmodule.subtype _ _ ⟨v, h⟩
  have hF {Λ : D.Lattice} (v : Λ.toSubmodule) : F v = (φ.hom Λ v : Λ.toSubmodule).val := by
    obtain ⟨c, hc, hcv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K Λ₀.toSubmodule
      Submodule.IsFullLattice.span_eq_top (v : V)
    refine smul_right_injective V hc ?_
    calc c • F v = F (c • v) := (map_smul F c _).symm
      _ = (φ.hom Λ (c • v) : Λ.toSubmodule).val := (hF₀ _ hcv).trans <|
        D.latticeSystem_hom_congr φ hcv (Λ.toSubmodule.smul_mem c v.property)
      _ = c • (φ.hom Λ v : Λ.toSubmodule).val := congrArg Subtype.val (map_smul (φ.hom Λ) c v)
  have hFB (b : B) (v : V) : F (b • v) = b • F v := by
    obtain ⟨c, hc, hcb⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K
      (Subalgebra.toSubmodule D.order) D.isMaximalOrder.isOrder.span_eq_top b
    obtain ⟨c', hc', hcv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K Λ₀.toSubmodule
      Submodule.IsFullLattice.span_eq_top v
    refine smul_right_injective V (mul_ne_zero hc hc') ?_
    calc (c * c') • F (b • v) = F ((c • b) • c' • v) := by
          rw [← map_smul, smul_assoc, smul_comm b c' v, mul_smul]
      _ = (c • b) • F (c' • v) :=
        (hF₀ _ (Λ₀.smul_mem hcb hcv)).trans <|
          (congrArg Subtype.val (φ.hom_action Λ₀ ⟨_, hcb⟩ (⟨_, hcv⟩ : Λ₀.toSubmodule))).trans <|
            (D.coe_latticeSystem_action Λ₀ ⟨_, hcb⟩ _).trans
              (congrArg ((c • b) • ·) (hF₀ _ hcv).symm)
      _ = (c * c') • b • F v := by rw [map_smul, smul_assoc, smul_comm b c', mul_smul]
  refine ⟨⟨{ F with map_smul' := hFB }, mem_endOrder_iff.2 fun Λ v hv ↦ ?_⟩, ?_⟩
  · exact (hF ⟨v, hv⟩).symm ▸ (φ.hom Λ (⟨v, hv⟩ : Λ.toSubmodule) : Λ.toSubmodule).property
  · ext Λ v
    exact Subtype.ext (hF v)

/-- The endomorphisms of the periodic system `Λ ↦ Λ` of an EL datum are the `B`-linear
endomorphisms of `V` which preserve the lattices. -/
noncomputable def endOrderEquiv : D.endOrder ≃ₐ[O] D.latticeSystem.Hom D.latticeSystem :=
  .ofBijective D.endOrderToHom ⟨D.endOrderToHom_injective, D.endOrderToHom_surjective⟩

@[simp]
theorem endOrderEquiv_apply (f : D.endOrder) : D.endOrderEquiv f = D.endOrderToHom f :=
  (rfl)

@[simp]
theorem endOrderEquiv_symm_endOrderToHom (f : D.endOrder) :
    D.endOrderEquiv.symm (D.endOrderToHom f) = f :=
  D.endOrderEquiv.symm_apply_apply f

@[simp]
theorem endOrderToHom_endOrderEquiv_symm (φ : D.latticeSystem.Hom D.latticeSystem) :
    D.endOrderToHom (D.endOrderEquiv.symm φ) = φ :=
  D.endOrderEquiv.apply_symm_apply φ

/-- The endomorphism of `V` given by an endomorphism `φ` of the system `Λ ↦ Λ` restricts to the
component of `φ` on every lattice. -/
@[simp]
theorem coe_endOrderEquiv_symm_apply (φ : D.latticeSystem.Hom D.latticeSystem) (Λ : D.Lattice)
    (v : Λ.toSubmodule) :
    (D.endOrderEquiv.symm φ).val v = (φ.hom Λ v : Λ.toSubmodule).val := by
  rw [← coe_endOrderToHom_hom, endOrderToHom_endOrderEquiv_symm]

/-- The order of endomorphisms preserving the lattices is a finite module over a noetherian ring,
because it embeds into the endomorphisms of one lattice. -/
instance finite_endOrder [IsNoetherianRing O] : Module.Finite O D.endOrder := by
  obtain ⟨Λ⟩ := (inferInstance : Nonempty D.Lattice)
  let ρ : D.endOrder →ₗ[O] D.latticeSystem.obj Λ →ₗ[O] D.latticeSystem.obj Λ :=
    { toFun f := ((D.endOrderToHom f).hom Λ).toLinearMap
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  have hρ : Function.Injective ρ := fun f g h ↦ D.endOrderToHom_hom_injective Λ <|
    Representation.IntertwiningMap.toLinearMap_injective _ _ h
  have := isNoetherian_linearMap O (D.latticeSystem.obj Λ) (D.latticeSystem.obj Λ)
  exact .of_injective ρ hρ

/-- The order of endomorphisms preserving the lattices is a free module over a principal ideal
domain. -/
instance free_endOrder [IsPrincipalIdealRing O] : Module.Free O D.endOrder := by
  have := IsDomain.of_faithfulSMul O K
  have := Module.IsTorsionFree.trans_faithfulSMul O K V
  infer_instance

section DiscreteValuationRing

variable [IsDomain O] [IsDiscreteValuationRing O] [IsScalarTower K B V]

omit [IsScalarTower K B V] in
/-- Let `b` be the image of an element of the maximal ideal of `O`. An endomorphism of `V` which
maps `b ^ k Λ₀` into `b ^ (k + 1) Λ₀` for every `k` preserves every lattice of the chain. -/
private theorem mem_endOrder_of_forall_zpow_smul {p : O} (hp : p ∈ maximalIdeal O)
    {b : D.normalizer} (hb : ((b : Bˣ) : B) = algebraMap O B p) {Λ₀ : D.Lattice}
    {g : Module.End B V}
    (hg : ∀ (k : ℤ), ∀ v ∈ (b ^ k • Λ₀).toSubmodule, g v ∈ (b ^ (k + 1) • Λ₀).toSubmodule) :
    g ∈ D.endOrder := mem_endOrder_iff.2 fun Λ v hv ↦ by
  obtain ⟨n, hn⟩ := Lattice.exists_pow_smul_le_of_mem_maximalIdeal hp hb Λ Λ₀
  obtain ⟨m, hm⟩ := Lattice.exists_pow_smul_le_of_mem_maximalIdeal hp hb Λ₀ Λ
  -- if `p ^ (k + 1) Λ₀ ≤ Λ` for some `k` with `v ∈ p ^ k Λ₀`, then `g v ∈ Λ`. Otherwise
  -- `Λ ≤ p ^ (k + 1) Λ₀`, and `k` can be increased
  have key (j : ℕ) : g v ∈ Λ.toSubmodule ∨ v ∈ (b ^ (j - n : ℤ) • Λ₀).toSubmodule := by
    induction j with
    | zero =>
      refine .inr (Lattice.toSubmodule_le_toSubmodule.2 ?_ hv)
      rw [Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast]
      exact Lattice.le_smul_iff.2 (by rwa [inv_inv])
    | succ j ih =>
      refine ih.elim .inl fun h ↦ ?_
      rw [Nat.cast_succ, add_sub_right_comm]
      exact (le_total (b ^ (j - n + 1 : ℤ) • Λ₀) Λ).imp (fun hle ↦ hle (hg _ v h))
        fun hle ↦ hle hv
  refine (key (n + m)).elim id fun h ↦ hm ?_
  have hle : b ^ (m + 1 : ℤ) • Λ₀ ≤ b ^ (m : ℤ) • Λ₀ :=
    Lattice.zpow_smul_antitone (hb ▸ D.order.algebraMap_mem p) Λ₀ (by simp)
  exact zpow_natCast b m ▸ hle (hg m v (by simpa using h))

/-- The order of endomorphisms preserving the lattices is an `O`-order in `End_B(V)`, if `O` is a
discrete valuation ring. -/
theorem isOrder_endOrder : IsOrder K D.endOrder := by
  refine isOrder_iff.2 ⟨inferInstance, eq_top_iff.2 fun f _ ↦ ?_⟩
  obtain ⟨Λ₀⟩ := (inferInstance : Nonempty D.Lattice)
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨b, hb⟩ := exists_normalizer_eq_algebraMap D hp.ne_zero
  have hpm : p ∈ maximalIdeal O := (mem_maximalIdeal p).2 hp.not_isUnit
  -- a multiple `c f` of `f` maps `Λ₀` into `p Λ₀`, and so `p ^ k Λ₀` into `p ^ (k + 1) Λ₀`
  obtain ⟨c, hc, hcf⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem K
    (b • Λ₀).toSubmodule Submodule.IsFullLattice.span_eq_top
    ((Submodule.IsLattice.fg K Λ₀.toSubmodule).map (f.restrictScalars O))
  have hcf' (k : ℤ) (v : V) (hv : v ∈ (b ^ k • Λ₀).toSubmodule) :
      (c • f) v ∈ (b ^ (k + 1) • Λ₀).toSubmodule := by
    have h := Lattice.smul_le_iff.1 (mul_smul (b ^ k) b Λ₀).ge _ <| hcf _ <|
      Submodule.mem_map_of_mem (Lattice.smul_le_iff.1 (inv_smul_smul (b ^ k) Λ₀).le v hv)
    rw [LinearMap.restrictScalars_apply, map_smul, smul_comm] at h
    simpa [zpow_add_one, smul_smul] using h
  have hc' : algebraMap O K c ≠ 0 := by simpa using hc
  rw [← inv_smul_smul₀ hc' f, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span <|
    D.mem_endOrder_of_forall_zpow_smul hpm hb hcf')

/-- The generic fibre of the order of endomorphisms preserving the lattices is `End_B(V)`, by the
map `x ⊗ f ↦ x f`. -/
noncomputable def endOrderBaseChangeEquiv : K ⊗[O] D.endOrder ≃ₐ[K] Module.End B V :=
  -- The subalgebra `D.endOrder` and the submodule `Subalgebra.toSubmodule D.endOrder` have the same
  -- elements, module structure and inclusion into `End_B(V)` by definition, so the statements on
  -- freeness and base change for one of them are statements for the other.
  have : (Subalgebra.toSubmodule D.endOrder).IsFullLattice K :=
    isOrder_iff_isFullLattice.1 D.isOrder_endOrder
  have : Module.Free O (Subalgebra.toSubmodule D.endOrder) := D.free_endOrder
  IsBaseChange.algEquiv (f := D.endOrder.val)
    (Submodule.isBaseChange_subtype (Subalgebra.toSubmodule D.endOrder))

@[simp]
theorem endOrderBaseChangeEquiv_tmul (x : K) (f : D.endOrder) :
    D.endOrderBaseChangeEquiv (x ⊗ₜ f) = x • f.val :=
  IsBaseChange.algEquiv_tmul ..

@[simp]
theorem endOrderBaseChangeEquiv_symm_coe (f : D.endOrder) :
    D.endOrderBaseChangeEquiv.symm (f : Module.End B V) = 1 ⊗ₜ f :=
  D.endOrderBaseChangeEquiv.symm_apply_eq.2 (by simp)

end DiscreteValuationRing

end FractionRing

/-- A `B`-linear automorphism of `V` is a unit of the order of endomorphisms preserving the lattices
if and only if it maps every lattice onto itself. -/
theorem mem_units_endOrder_iff {u : (Module.End B V)ˣ} :
    u ∈ D.endOrder.toSubmonoid.units ↔
      ∀ (Λ : D.Lattice) (v : V), u.val v ∈ Λ.toSubmodule ↔ v ∈ Λ.toSubmodule := by
  simp only [Submonoid.mem_units_iff, Subsemiring.mem_toSubmonoid, Subalgebra.mem_toSubsemiring,
    mem_endOrder_iff]
  refine ⟨fun h Λ v ↦ ⟨fun hv ↦ ?_, h.1 Λ v⟩, fun h ↦ ⟨fun Λ v ↦ (h Λ v).2, fun Λ v hv ↦ ?_⟩⟩
  · simpa [← mul_apply_eq_comp] using h.2 Λ _ hv
  · refine (h Λ _).1 ?_
    simpa [← mul_apply_eq_comp] using hv

end TauCeti.ELDatum
