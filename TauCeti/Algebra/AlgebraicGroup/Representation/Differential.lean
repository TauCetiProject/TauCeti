/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Transport
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.LinearAlgebra.End.DualNumber
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Lie.Faithful

/-!
# Differentiating a comodule representation

A right comodule over a commutative bialgebra carries a representation of its tangent
Lie algebra at the identity. A counit-valued derivation acts by contraction of the coaction.
This is the infinitesimal part of the existing action on dual-number points, and comodule
morphisms intertwine the differentiated actions, and subcomodules are stable under them.
Restriction along a group morphism commutes with differentiation.
Pairing the differentiated action with a functional recovers the tangent vector applied to the
corresponding matrix coefficient.
The point `1 + ε d` of a tangent vector `d` acts by the first-order endomorphism of the
differentiated action of `d` (`Derivation.endOfPoint_dualNumberPoint`). A morphism from a
representation to the restriction of a representation along a group homomorphism intertwines the
differentiated actions up to the differential of that homomorphism
(`TauCeti.Comodule.comp_differential_eq_derivationComp`).
Over a field, if the Lie algebra is finite-dimensional and the differentiated action is faithful, it
is already faithful on a finite-dimensional subcomodule
(`TauCeti.Subcomodule.exists_finite_subcomodule_differential_injective`).

The differentiated action makes a comodule a Lie module over the tangent Lie algebra
(`TauCeti.Comodule.differentialLieRingModule`, `TauCeti.Comodule.differentialLieModule`), so that
results on Lie modules apply to it. This structure is not an instance, since a comodule can carry
another Lie module structure; proofs introduce it locally.

The construction works over any commutative ring, for comodules of arbitrary rank, without
smoothness or an antipode. For coordinate Hopf algebras it differentiates rational group
representations, providing the passage to Lie-algebra representations used in complete
reducibility arguments.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.7.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§3 and 12.
-/

public section

namespace TauCeti.Comodule

open WithConv TensorProduct

variable {R H M N : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
variable [AddCommGroup M] [Module R M] [Comodule R H M]
variable [AddCommGroup N] [Module R N] [Comodule R H N]

section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The differentiated representation of a comodule: contract its coaction against a
counit-valued derivation. -/
noncomputable def differential :
    Derivation R H (Bialgebra.CounitAlgebra R H R) →ₗ⁅R⁆ Module.End R M where
  toFun d := convolutionAction (R := R) (C := H) (M := M) (toConv
    ((Bialgebra.CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ d.toLinearMap))
  map_add' d e := by
    simp only [Derivation.coe_add_linearMap, LinearMap.comp_add, toConv_add, map_add]
  map_smul' r d := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    apply ofConv_injective
    ext x
    exact algEquivSelf_derivation_smul_apply r d x
  map_lie' {d e} := by
    rw [Derivation.toConv_algEquivSelf_comp_lie, map_sub, map_mul, map_mul,
      LieRing.of_associative_ring_bracket]

end

variable (M) in
/-- The differentiated representation is the action of the convolution algebra of linear maps
`H → R`, restricted to counit-valued derivations. -/
theorem differential_eq_convolutionAction (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    differential (R := R) (H := H) (M := M) d = convolutionAction (R := R) (C := H) (M := M)
      (toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ d.toLinearMap)) :=
  (rfl)

/-- The action of a tangent vector is contraction of the coaction by its underlying functional. -/
@[simp]
theorem differential_apply (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (m : M) :
    differential (R := R) (H := H) (M := M) d m = LinearMap.tensorComponent
      ((Bialgebra.CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ d.toLinearMap)
      (coact (R := R) (C := H) m) := by
  rw [differential_eq_convolutionAction, convolutionAction_apply, ofConv_toConv]

variable (M) in
/-- Differentiating a representation restricted along a bialgebra morphism agrees with
precomposing its differentiated representation with the tangent map. -/
theorem differential_corestrict {K : Type*} [CommRing K] [Bialgebra R K]
    (f : H →ₐc[R] K) (d : Derivation R K (Bialgebra.CounitAlgebra R K R)) (m : M) :
    letI : Comodule R K M := Corestrict f.toCoalgHom
    differential (R := R) (H := K) (M := M) d m =
      differential (R := R) (H := H) (M := M) (derivationComp f d) m := by
  let _ : Comodule R K M := Corestrict f.toCoalgHom
  have hcomp :
      (((Bialgebra.CounitAlgebra.algEquivSelf R K R).toLinearMap ∘ₗ d.toLinearMap).comp
        f.toCoalgHom.toLinearMap) =
      (Bialgebra.CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ
        (derivationComp f d).toLinearMap := by
    ext h
    exact (algEquivSelf_derivationComp_apply f d h).symm
  simp only [differential_apply, corestrict_coact_apply, LinearMap.tensorComponent_map,
    LinearMap.id_apply, hcomp]

section LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R H M) in
/-- The Lie ring module structure on a comodule given by its differentiated representation. -/
noncomputable abbrev differentialLieRingModule :
    LieRingModule (Derivation R H (Bialgebra.CounitAlgebra R H R)) M :=
  .compLieHom M (differential (R := R) (H := H) (M := M))

variable (R H M) in
/-- The differentiated representation makes a comodule a Lie module over the tangent Lie algebra. -/
theorem differentialLieModule :
    letI := differentialLieRingModule R H M
    LieModule R (Derivation R H (Bialgebra.CounitAlgebra R H R)) M :=
  .compLieHom M (differential (R := R) (H := H) (M := M))

/-- In the Lie module structure on a comodule, the bracket is the differentiated action. -/
@[simp]
theorem lie_eq_differential (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (m : M) :
    letI := differentialLieRingModule R H M
    ⁅d, m⁆ = differential (R := R) (H := H) (M := M) d m := by
  rw [LieRingModule.compLieHom_apply, Module.End.lie_apply]

/-- The endomorphisms attached to the Lie module structure on a comodule are those of the
differentiated representation. -/
@[simp]
theorem toEnd_eq_differential (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    letI := differentialLieRingModule R H M
    haveI := differentialLieModule R H M
    LieModule.toEnd R (Derivation R H (Bialgebra.CounitAlgebra R H R)) M d =
      differential (R := R) (H := H) (M := M) d :=
  LieHom.congr_fun (LieModule.toEnd_compLieHom_moduleEnd _) d

end LieModule

/-- A rationally fixed vector is killed by the differentiated representation over any
commutative base ring. -/
theorem differential_eq_zero_of_coact_eq_tmul_one {m : M}
    (hm : coact (R := R) (C := H) m = m ⊗ₜ[R] (1 : H))
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    differential (R := R) (H := H) d m = 0 := by
  simp only [differential_apply, hm, LinearMap.tensorComponent_tmul, LinearMap.comp_apply,
    Derivation.coeFn_coe, Derivation.map_one_eq_zero, map_zero, zero_smul]

/-- Every comodule morphism intertwines the differentiated representations. -/
@[simp↓]
theorem Hom.map_differential (f : Hom R H M N)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (m : M) :
    f (differential (R := R) (H := H) (M := M) d m) =
      differential (R := R) (H := H) (M := N) d (f m) := by
  rw [differential_eq_convolutionAction, differential_eq_convolutionAction,
    f.map_convolutionAction]

/-- The coefficient of `ε` in the action of a tangent dual-number point on `1 ⊗ m`
is the differentiated action on `m`. The counit coefficient algebra is identified with `R`
by its canonical algebra equivalence. -/
theorem snd_endOfPoint_derivationToTrivSqZeroExtEquivLift
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (m : M) :
    TensorProduct.lid R M
      (LinearMap.rTensor M
        ((Bialgebra.CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ
          (TrivSqZeroExt.sndHom (Bialgebra.CounitAlgebra R H R)
            (Bialgebra.CounitAlgebra R H R)).restrictScalars R)
        (endOfPoint M (derivationToTrivSqZeroExtEquivLift R H
          (Bialgebra.CounitAlgebra R H R) d).val (1 ⊗ₜ[R] m))) =
      differential (R := R) (H := H) (M := M) d m := by
  rw [endOfPoint_tmul, differential_apply]
  induction coact (R := R) (C := H) m using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, TensorProduct.smul_add, hx, hy]
  | tmul n h =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, one_mul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, TrivSqZeroExt.sndHom_apply,
      AlgHom.toLinearMap_apply, derivationToTrivSqZeroExtEquivLift_apply_snd,
      Derivation.coeFn_coe, LinearEquiv.coe_toLinearMap,
      TensorProduct.lid_tmul, LinearMap.tensorComponent_tmul]

/-- Differentiating the comodule structure transported along a linear equivalence conjugates the
differentiated representation by that equivalence. -/
theorem differential_transport {P : Type*} [AddCommGroup P] [Module R P] (e : M ≃ₗ[R] P)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (p : P) :
    letI : Comodule R H P := Transport (R := R) (C := H) e
    differential (R := R) (H := H) (M := P) d p =
      e (differential (R := R) (H := H) (M := M) d (e.symm p)) := by
  let _ : Comodule R H P := Transport (R := R) (C := H) e
  have h := (transportToHom (R := R) (C := H) e).map_differential d (e.symm p)
  simpa only [transportToHom_apply, LinearEquiv.apply_symm_apply] using h.symm

/-- Differentiating the direct-sum comodule structure on `M × N` acts componentwise. -/
theorem differential_prod
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (p : M × N) :
    letI : Comodule R H (M × N) := Prod
    differential (R := R) (H := H) (M := M × N) d p =
      (differential (R := R) (H := H) (M := M) d p.1,
        differential (R := R) (H := H) (M := N) d p.2) := by
  let _ : Comodule R H (M × N) := Prod
  refine _root_.Prod.ext ?_ ?_
  · simpa only [prodFst_apply] using (prodFst (R := R) (C := H) (M := M) (N := N)).map_differential
      d p
  · simpa only [prodSnd_apply] using (prodSnd (R := R) (C := H) (M := M) (N := N)).map_differential
      d p

/-- Differentiating `Comodule.pi` acts coordinatewise. -/
theorem differential_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Type*)
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] (c : ∀ i, Comodule R H (B i))
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (f : ∀ i, B i) (i : ι) :
    (@differential R H (∀ j, B j) _ _ _ _ _ (pi (R := R) (C := H) B c) d f) i =
      @differential R H (B i) _ _ _ _ _ (c i) d (f i) := by
  let _ := pi (R := R) (C := H) B c; let _ := c i
  simpa only [piProj_apply] using (piProj (R := R) (C := H) B c i).map_differential d f

omit [Comodule R H N] in
/-- A linear map that is compatible with the coactions intertwines the differentiated
representations. Here the comodule structure on the target is an explicit argument, for use with a
second structure on the same module. -/
private theorem apply_differential_of_rTensor_coact (c : Comodule R H N) {f : M →ₗ[R] N}
    (hf : f.rTensor H ∘ₗ coact (R := R) (C := H) (M := M) = c.coact ∘ₗ f)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) (m : M) :
    f (differential (R := R) (H := H) (M := M) d m) =
      differential (R := R) (H := H) (M := N) d (f m) :=
  ({ toLinearMap := f, map_coact := hf } : Hom R H M N).map_differential d m

/-- Let `σ : G' → G` be a homomorphism of groups, and let `F` be a morphism from a representation
`P` of `G'` to the restriction of a representation `M` of `G` along `σ`, that is `F g = σ(g) F` for
all points `g` of `G'`. Then `F d = dσ(d) F` for each tangent vector `d` of `G'` at the identity. -/
theorem comp_differential_eq_derivationComp {K P : Type*} [CommRing K] [Bialgebra R K]
    [AddCommGroup P] [Module R P] [Comodule R K P] {σ : H →ₐc[R] K} {F : P →ₗ[R] M}
    (hF : F.rTensor K ∘ₗ coact (R := R) (C := K) (M := P) =
      corestrictCoact (M := M) σ.toCoalgHom ∘ₗ F)
    (d : Derivation R K (Bialgebra.CounitAlgebra R K R)) :
    F ∘ₗ differential (R := R) (H := K) (M := P) d =
      differential (R := R) (H := H) (M := M) (derivationComp σ d) ∘ₗ F := by
  refine LinearMap.ext fun m ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← differential_corestrict M σ d (F m)]
  exact apply_differential_of_rTensor_coact (Corestrict σ.toCoalgHom) hF d m

end TauCeti.Comodule

namespace Derivation

open TauCeti

variable {R H M : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
variable [AddCommGroup M] [Module R M] [Comodule R H M]

/-- A tangent vector at the identity, applied to a matrix coefficient `c(φ, m)`, is the
functional `φ` applied to the differentiated action of the tangent vector on `m`. -/
theorem apply_matrixCoefficient (d : Derivation R H (Bialgebra.CounitAlgebra R H R))
    (φ : Module.Dual R M) (m : M) :
    Bialgebra.CounitAlgebra.algEquivSelf R H R
        (d (Comodule.matrixCoefficient (R := R) (C := H) φ m)) =
      φ (Comodule.differential (R := R) (H := H) (M := M) d m) := by
  simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    Derivation.coeFn_coe, Comodule.coactComponent_apply, Comodule.differential_apply] using
    LinearMap.apply_matrixCoefficient
      ((Bialgebra.CounitAlgebra.algEquivSelf R H R).toLinearMap ∘ₗ d.toLinearMap) φ m

open Comodule DualNumber TensorProduct in
/-- **The action of a tangent dual-number point.** The `R[ε]`-point `1 + ε d` given by a tangent
vector `d` acts on the scalar extension of `M` by `1 + ε D`, where `D` is the differentiated action
of `d`. -/
theorem endOfPoint_dualNumberPoint {R H M : Type*} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [AddCommGroup M] [Module R M] [Comodule R H M]
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    endOfPoint M d.dualNumberPoint.ofConv =
      Module.End.firstOrder ((differential (R := R) (H := H) (M := M) d).baseChange R) := by
  refine LinearMap.ext_one_tmul fun m ↦ ?_
  rw [Module.End.firstOrder_one_tmul, LinearMap.baseChange_tmul, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, map_one, smul_tmul', smul_eq_mul, mul_one]
  have h1 : (1 : R[ε]) ⊗ₜ[R] m = 1 ⊗ₜ TensorProduct.rid R M
      ((Coalgebra.counit (R := R) (A := H)).lTensor M (coact (R := R) (C := H) m)) := by
    rw [Comodule.lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]
  rw [endOfPoint_tmul, one_smul, differential_apply, h1]
  induction coact (R := R) (C := H) m with
  | add a b ha hb => simp only [map_add, tmul_add, ha, hb]; abel
  | tmul n h =>
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.comm_tmul,
      LinearMap.tensorComponent_tmul, TensorProduct.rid_tmul, Derivation.dualNumberPoint_apply,
      LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe, tmul_smul,
      add_tmul, Algebra.algebraMap_self_apply]
    congr 1
    · rw [smul_tmul']; congr 1; ext <;> simp
    -- `algEquivSelf_apply` would leave `d h` in `CounitAlgebra R H R`, where `simp` cannot compute.
    · rw [smul_tmul']; congr 1; ext <;> simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]

end Derivation

namespace TauCeti.Subcomodule

variable {R H M : Type*} [CommRing R] [CommRing H] [Bialgebra R H]
variable [AddCommGroup M] [Module R M] [Comodule R H M]

/-- A subcomodule is stable under the differentiated action of every tangent vector. -/
theorem differential_mem (N : Subcomodule R H M)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) {m : M} (hm : m ∈ N) :
    Comodule.differential (R := R) (H := H) (M := M) d m ∈ N := by
  rw [Comodule.differential_apply, LinearMap.tensorComponent_def]
  exact N.rid_lTensor_coact_mem _ hm

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Over a field, if the Lie algebra is finite-dimensional and the differential of a representation
is injective, then the differential of some finite-dimensional subrepresentation is injective. The
Lie algebra has to be finite-dimensional, because it embeds into the endomorphisms of the
subrepresentation. -/
theorem exists_finite_subcomodule_differential_injective {k H V : Type*} [Field k] [CommRing H]
    [Bialgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V]
    [FiniteDimensional k (Derivation k H (Bialgebra.CounitAlgebra k H k))]
    (hV : Function.Injective (Comodule.differential (R := k) (H := H) (M := V))) :
    ∃ N : Subcomodule k H V, Module.Finite k N.toSubmodule ∧
      Function.Injective (Comodule.differential (R := k) (H := H) (M := N)) := by
  -- Among the finite-dimensional subcomodules, take one with the smallest kernel.
  let S : Set (Submodule k (Derivation k H (Bialgebra.CounitAlgebra k H k))) :=
    {P | ∃ N : Subcomodule k H V, Module.Finite k N.toSubmodule ∧
      (Comodule.differential (R := k) (H := H) (M := N)).toLinearMap.ker = P}
  obtain ⟨_, ⟨N, hN, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal S
    (let ⟨N, hN, _⟩ := exists_finite_subcomodule_of_setFinite (R := k) (C := H)
      (Set.finite_empty (α := V)); ⟨_, N, hN, rfl⟩)
  -- A tangent vector acts by zero on a subcomodule exactly when it kills its elements in `V`.
  have hker (P : Subcomodule k H V) (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
      d ∈ (Comodule.differential (R := k) (H := H) (M := P)).toLinearMap.ker ↔
        ∀ x ∈ P, Comodule.differential (R := k) (H := H) (M := V) d x = 0 := by
    have happ (x : P) : (Comodule.differential (R := k) (H := H) (M := P) d x : V) =
        Comodule.differential (R := k) (H := H) (M := V) d x := by
      simpa only [subtype_apply] using P.subtype.map_differential d x
    rw [LinearMap.mem_ker, LieHom.coe_toLinearMap, LinearMap.ext_iff, Subtype.forall]
    refine forall₂_congr fun x hx ↦ ?_
    rw [← happ ⟨x, hx⟩, LinearMap.zero_apply, ZeroMemClass.coe_eq_zero]
  refine ⟨N, hN, (injective_iff_map_eq_zero _).2 fun d hd ↦ (injective_iff_map_eq_zero _).1 hV d <|
    LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨N', hN', hle⟩ := exists_finite_subcomodule_of_fg (R := k) (C := H)
    (N.toSubmodule ⊔ k ∙ v) ((Module.Finite.iff_fg.1 hN).sup (Submodule.fg_span_singleton v))
  have heq := eq_of_le_of_not_lt (fun d hd ↦ (hker N d).2 fun x hx ↦
    (hker N' d).1 hd x (hle (Submodule.mem_sup_left hx))) (hmin _ ⟨N', hN', rfl⟩)
  rw [LinearMap.zero_apply]
  exact (hker N' d).1 (heq ▸ LinearMap.mem_ker.2 hd) v
    (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))

end TauCeti.Subcomodule

namespace LinearMap

open TauCeti

/-- The graph of a linear map intertwining differentiated actions is stable under
those actions, over any commutative base ring. -/
theorem differential_mem_graph
    {R : Type*} [CommRing R] {H : Type*} [CommRing H] [Bialgebra R H]
    {M : Type*} [AddCommGroup M] [Module R M] [Comodule R H M]
    {N : Type*} [AddCommGroup N] [Module R N] [Comodule R H N]
    (f : M →ₗ[R] N)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R))
    (hf : ∀ m : M, f (Comodule.differential (R := R) (H := H) d m) =
      Comodule.differential (R := R) (H := H) d (f m))
    {z : M × N}
    (hz : z ∈ f.graph) :
    let : Comodule R H (M × N) := Comodule.Prod
    Comodule.differential (R := R) (H := H) d z ∈ f.graph := by
  let : Comodule R H (M × N) := Comodule.Prod
  have hfst := (Comodule.prodFst (R := R) (C := H) (M := M) (N := N)).map_differential d z
  have hsnd := (Comodule.prodSnd (R := R) (C := H) (M := M) (N := N)).map_differential d z
  simp only [Comodule.prodFst_apply] at hfst
  simp only [Comodule.prodSnd_apply] at hsnd
  rw [mem_graph_iff] at hz ⊢
  rw [hsnd, hfst, hz, hf]

end LinearMap
