/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Signed
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic

/-!
# Sign components of modules over the quantized enveloping algebra

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q`. For a character `σ` of the lattice
`Y` with values in `{±1}`, the *sign component* `M^σ` is the sum of the signed weight spaces
`M_(λ,σ)`. It is a `U`-submodule, the largest signed submodule of sign `σ`.

At a generic parameter in characteristic different from two the sign components are independent. If
moreover `M` is finite-dimensional and every `K_y` acts diagonalizably with eigenvalues in `±q^ℤ`,
then `M` is the direct sum of its sign components: the signs and the exponents of the eigenvalues
on a joint eigenvector of the `K_y` are additive in `y`, so they come from a character `σ` and,
because the pairing is perfect, from a weight `λ`. No condition on the type of the Cartan datum is
used.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.signComponent`: the sign component `M^σ`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.exists_mem_signedWeightSpace`: a joint eigenvector of the
  `K_y` with eigenvalues in `±q^ℤ` lies in a signed weight space.
* `TauCeti.QuantizedEnvelopingAlgebra.isSignedWeightModule_signComponent`: `M^σ` is signed of
  sign `σ`.
* `TauCeti.QuantizedEnvelopingAlgebra.map_mem_signComponent`: `U`-linear maps send `M^σ` to `N^σ`.
* `TauCeti.QuantizedEnvelopingAlgebra.iSup_eigenspace_k_eq_top_of_mem_closure`: for `q ≠ 0`, the
  `y` for which `K_y` acts diagonalizably with eigenvalues in `±q^ℤ` form a subgroup of `Y`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsSignedWeightModule.iSup_eigenspace_k_eq_top`,
  `TauCeti.QuantizedEnvelopingAlgebra.iSup_eigenspace_k_eq_top_of_surjective`: on a signed module
  every `K_y` acts diagonalizably with eigenvalues in `±q^ℤ`, and this passes to quotients.
* `TauCeti.QuantizedEnvelopingAlgebra.isInternal_signComponent`: the decomposition into sign
  components.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197, Theorem 1.1 and Remark 2.2.
* J. C. Jantzen, *Lectures on Quantum Groups*, Chapter 5.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- `U` preserves the sum of the signed weight spaces of one sign. -/
private theorem smul_mem_iSup_signedWeightSpace {σ : Multiplicative Y →* ℤˣ}
    (u : QuantizedEnvelopingAlgebra D q) {m : M}
    (hm : m ∈ ⨆ lam : X, signedWeightSpace D q M σ lam) :
    u • m ∈ ⨆ lam : X, signedWeightSpace D q M σ lam := by
  have key (u : QuantizedEnvelopingAlgebra D q) (g : X → X)
      (h : ∀ lam, ∀ m ∈ signedWeightSpace D q M σ lam, u • m ∈ signedWeightSpace D q M σ (g lam))
      {m : M} (hm : m ∈ ⨆ lam : X, signedWeightSpace D q M σ lam) :
      u • m ∈ ⨆ lam : X, signedWeightSpace D q M σ lam := by
    induction hm using Submodule.iSup_induction' with
    | mem lam m hm => exact Submodule.mem_iSup_of_mem _ (h lam m hm)
    | zero => rw [smul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  exact Submodule.smul_mem_of_quantizedEnvelopingAlgebra_generators _
    (fun i _ => key _ _ fun _ _ hm => e_smul_mem_signedWeightSpace hm i)
    (fun i _ => key _ _ fun _ _ hm => f_smul_mem_signedWeightSpace hm i)
    (fun y _ => key _ id fun _ _ hm => k_smul_mem_signedWeightSpace hm y) u hm

/-! ### The sign components -/

section Component

variable (D q M)

/-- The **sign component** `M^σ` of a module: the sum of the signed weight spaces of sign `σ`. -/
noncomputable def signComponent (σ : Multiplicative Y →* ℤˣ) :
    Submodule (QuantizedEnvelopingAlgebra D q) M where
  __ := ⨆ lam : X, signedWeightSpace D q M σ lam
  smul_mem' u _ hm := smul_mem_iSup_signedWeightSpace u hm

variable {D q M} {σ : Multiplicative Y →* ℤˣ}

/-- A vector lies in the sign component if and only if it is a sum of vectors in the signed weight
spaces of sign `σ`. -/
theorem mem_signComponent {m : M} :
    m ∈ signComponent D q M σ ↔ m ∈ ⨆ lam : X, signedWeightSpace D q M σ lam :=
  Iff.rfl

/-- Over `K`, the sign component is the sum of the signed weight spaces. -/
theorem restrictScalars_signComponent : (signComponent D q M σ).restrictScalars K =
    ⨆ lam : X, signedWeightSpace D q M σ lam :=
  (rfl)

/-- A module is signed of sign `σ` if and only if it is its own sign component. -/
@[simp]
theorem signComponent_eq_top_iff :
    signComponent D q M σ = ⊤ ↔ IsSignedWeightModule D q M σ := by
  rw [isSignedWeightModule_iff, ← restrictScalars_signComponent,
    Submodule.restrictScalars_eq_top_iff]

/-- The signed weight spaces of sign `σ` lie in the sign component. -/
theorem mem_signComponent_of_mem_signedWeightSpace {lam : X} {m : M}
    (hm : m ∈ signedWeightSpace D q M σ lam) : m ∈ signComponent D q M σ :=
  mem_signComponent.mpr (Submodule.mem_iSup_of_mem lam hm)

/-- The sign component `M^σ` is a signed module of sign `σ`. -/
theorem isSignedWeightModule_signComponent :
    IsSignedWeightModule D q (signComponent D q M σ) σ := by
  refine isSignedWeightModule_iff.mpr (Submodule.eq_top_iff'.mpr fun ⟨m, hm⟩ => ?_)
  have hm' := mem_signComponent.mp hm
  induction hm' using Submodule.iSup_induction' with
  | mem lam m hm' =>
    exact Submodule.mem_iSup_of_mem lam
      (mem_signedWeightSpace.mpr fun y => Subtype.ext (mem_signedWeightSpace.mp hm' y))
  | zero => exact zero_mem _
  | add a b ha hb iha ihb => exact add_mem (iha ha) (ihb hb)

/-- A `U`-linear map `M → N` sends the sign component `M^σ` to `N^σ`. -/
theorem map_mem_signComponent {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) {m : M} (hm : m ∈ signComponent D q M σ) :
    g m ∈ signComponent D q N σ := by
  have key : ⨆ lam : X, signedWeightSpace D q M σ lam ≤
      ((signComponent D q N σ).restrictScalars K).comap (g.restrictScalars K) :=
    iSup_le fun lam x hx =>
      mem_signComponent_of_mem_signedWeightSpace (map_mem_signedWeightSpace g hx)
  exact key (mem_signComponent.mp hm)

/-- The sign component `M^σ` contains every signed submodule of sign `σ`. -/
theorem le_signComponent {S : Submodule (QuantizedEnvelopingAlgebra D q) M}
    (hS : IsSignedWeightModule D q S σ) : S ≤ signComponent D q M σ := fun m hm =>
  map_mem_signComponent S.subtype (m := ⟨m, hm⟩)
    (signComponent_eq_top_iff.mpr hS ▸ Submodule.mem_top)

/-- At a generic parameter in characteristic different from two, the sign components are
independent. -/
theorem iSupIndep_signComponent [NeZero (2 : K)] (hq : IsGenericQuantumParameter q) :
    iSupIndep (signComponent D q M) := by
  rw [← Submodule.iSupIndep_restrictScalars_iff K]
  simp only [restrictScalars_signComponent]
  intro σ
  have h : Disjoint (⨆ p ∈ {p : (Multiplicative Y →* ℤˣ) × X | p.1 = σ},
        signedWeightSpace D q M p.1 p.2)
      (⨆ p ∈ {p : (Multiplicative Y →* ℤˣ) × X | p.1 ≠ σ}, signedWeightSpace D q M p.1 p.2) :=
    (iSupIndep_signedWeightSpace (D := D) (M := M) hq).disjoint_biSup_biSup
      (Set.disjoint_left.mpr fun _ hp hp' => hp' hp)
  refine h.mono ?_ ?_
  · exact iSup_le fun lam => le_biSup (fun p => signedWeightSpace D q M p.1 p.2)
      (show (σ, lam) ∈ {p : (Multiplicative Y →* ℤˣ) × X | p.1 = σ} from rfl)
  · exact iSup₂_le fun τ hτ => iSup_le fun lam =>
      le_biSup (fun p => signedWeightSpace D q M p.1 p.2)
        (show (τ, lam) ∈ {p : (Multiplicative Y →* ℤˣ) × X | p.1 ≠ σ} from hτ)

end Component

/-! ### Joint eigenvectors with eigenvalues in `±q^ℤ` -/

section Eigenvector

/-- At a generic parameter, a nonzero joint eigenvector of the `K_y` with eigenvalues in `±q^ℤ` lies
in a signed weight space. -/
theorem exists_mem_signedWeightSpace (hq : IsGenericQuantumParameter q) {m : M} (hm : m ≠ 0)
    {χ : Y → K} (hmχ : ∀ y, k D q y • m = χ y • m)
    (hχ : ∀ y, ∃ (ε : ℤˣ) (n : ℤ), χ y = ((ε : ℤ) : K) * q ^ n) :
    ∃ (σ : Multiplicative Y →* ℤˣ) (lam : X), (∀ y, χ y =
      ((σ (.ofAdd y) : ℤ) : K) * q ^ D.pairing lam y) ∧ m ∈ signedWeightSpace D q M σ lam := by
  obtain ⟨σ, lam, h⟩ := exists_eq_sign_mul_zpow_pairing (D := D) hq (χ := χ)
    (fun y z => smul_left_injective K hm <| by
      beta_reduce
      rw [← hmχ, k_add, mul_smul, hmχ z, smul_comm, hmχ y, smul_smul, mul_comm]) hχ
  exact ⟨σ, lam, h, mem_signedWeightSpace.mpr fun y => by rw [hmχ, h]⟩

/-- On a signed module every `K_y` acts diagonalizably with eigenvalues in `±q^ℤ`. -/
theorem IsSignedWeightModule.iSup_eigenspace_k_eq_top {σ : Multiplicative Y →* ℤˣ}
    (hM : IsSignedWeightModule D q M σ) (y : Y) :
    ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤ :=
  top_le_iff.mp <| (isSignedWeightModule_iff.mp hM).ge.trans <| iSup_le fun lam _ hm =>
    Submodule.mem_iSup_of_mem (σ (.ofAdd y)) <| Submodule.mem_iSup_of_mem (D.pairing lam y) <|
      End.mem_eigenspace_iff.mpr (mem_signedWeightSpace.mp hm y)

/-- If `K_y` acts diagonalizably on `M` with eigenvalues in `±q^ℤ`, then also on every quotient of
`M`. -/
theorem iSup_eigenspace_k_eq_top_of_surjective {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    {g : M →ₗ[QuantizedEnvelopingAlgebra D q] N} (hg : Function.Surjective g) {y : Y}
    (h : ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤) :
    ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K N (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤ := by
  have hg' : Function.Surjective (g.restrictScalars K) := by
    simpa only [LinearMap.coe_restrictScalars] using hg
  rw [eq_top_iff, ← LinearMap.range_eq_top.mpr hg', LinearMap.range_eq_map, ← h]
  simp only [Submodule.map_iSup]
  exact iSup₂_mono fun ε n =>
    End.map_genEigenspace_le (g.restrictScalars K) (LinearMap.ext fun m => by simp) _ 1

/-- The operators by which `K_y` and `K_z` act commute. -/
private theorem commute_toLinearMap_k (y z : Y) :
    Commute (DistribSMul.toLinearMap K M (k D q y)) (DistribSMul.toLinearMap K M (k D q z)) :=
  LinearMap.ext fun m => by simp [← mul_smul, add_comm]

/-- **The eigenvalue condition passes to the generated subgroup.** Let `q ≠ 0`. If `K_y` acts
diagonalizably with eigenvalues in `±q^ℤ` for every `y ∈ S`, then so it does for every `y` in the
subgroup of `Y` generated by `S`. The module need not be finite-dimensional. -/
theorem iSup_eigenspace_k_eq_top_of_mem_closure (hq : q ≠ 0) {S : Set Y}
    (hS : ∀ y ∈ S, ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤)
    {y : Y} (hy : y ∈ AddSubgroup.closure S) :
    ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤ := by
  have hmul (ε ε' : ℤˣ) (n n' : ℤ) : (((ε * ε' : ℤˣ) : ℤ) : K) * q ^ (n + n') =
      ((ε : ℤ) : K) * q ^ n * (((ε' : ℤ) : K) * q ^ n') := by
    rw [zpow_add₀ hq, Units.val_mul, Int.cast_mul, mul_mul_mul_comm]
  induction hy using AddSubgroup.closure_induction with
  | mem y hy => exact hS y hy
  | zero =>
    exact Submodule.eq_top_iff'.mpr fun m => Submodule.mem_iSup_of_mem 1 <|
      Submodule.mem_iSup_of_mem 0 (End.mem_eigenspace_iff.mpr (by simp))
  | add y z _ _ hy hz =>
    rw [iSup_prod'] at hz
    refine top_le_iff.mp (hy.ge.trans (iSup₂_le fun ε n => ?_))
    -- `K_z` preserves the eigenspaces of `K_y`, so these split into joint eigenspaces.
    have hsplit := Submodule.inf_iSup_eigenspace_algebraMap (k := K)
      (f := DistribSMul.toLinearMap K M (k D q z))
      (End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n))
      (End.mapsTo_genEigenspace_of_comm (commute_toLinearMap_k y z) _ 1)
      (fun p : ℤˣ × ℤ => ((p.1 : ℤ) : K) * q ^ p.2)
    simp only [Algebra.algebraMap_self_apply] at hsplit
    rw [hz, inf_top_eq] at hsplit
    rw [hsplit]
    refine iSup_le fun ⟨ε', n'⟩ m hm => Submodule.mem_iSup_of_mem (ε * ε') <|
      Submodule.mem_iSup_of_mem (n + n') (End.mem_eigenspace_iff.mpr ?_)
    have h := End.mem_eigenspace_iff.mp hm.1
    have h' := End.mem_eigenspace_iff.mp hm.2
    simp only [DistribSMul.toLinearMap_apply] at h h' ⊢
    rw [k_add, mul_smul, h', smul_comm, h, smul_smul, hmul, mul_comm]
  | neg y _ hy =>
    refine top_le_iff.mp (hy.ge.trans (iSup₂_le fun ε n m hm => Submodule.mem_iSup_of_mem ε <|
      Submodule.mem_iSup_of_mem (-n) (End.mem_eigenspace_iff.mpr ?_)))
    have h := End.mem_eigenspace_iff.mp hm
    simp only [DistribSMul.toLinearMap_apply] at h ⊢
    have h1 : ((ε : ℤ) : K) * q ^ (-n) * (((ε : ℤ) : K) * q ^ n) = 1 := by
      rw [← hmul, neg_add_cancel, zpow_zero, mul_one, Units.val_mul, Int.cast_mul,
        Int.cast_units_mul_self]
    calc k D q (-y) • m = (((ε : ℤ) : K) * q ^ (-n)) • k D q (-y) • k D q y • m := by
          rw [h, smul_comm (k D q (-y)), smul_smul, h1, one_smul]
      _ = (((ε : ℤ) : K) * q ^ (-n)) • m := by rw [← mul_smul (k D q (-y)), k_neg_mul_k, one_smul]

/-- **A finite-dimensional module on which every `K_y` acts diagonalizably with eigenvalues in
`±q^ℤ` is spanned by its signed weight spaces**, for generic `q`. -/
theorem iSup_signedWeightSpace_eq_top [Module.Finite K M] (hq : IsGenericQuantumParameter q)
    (h : ∀ y, ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤) :
    ⨆ (σ : Multiplicative Y →* ℤˣ) (lam : X), signedWeightSpace D q M σ lam = ⊤ := by
  let g : Y → End K M := fun y => DistribSMul.toLinearMap K M (k D q y)
  have htop (y : Y) : ⨆ μ, (g y).eigenspace μ = ⊤ := top_le_iff.mp <|
    (h y).ge.trans <| iSup₂_le fun ε n => le_iSup (g y).eigenspace _
  rw [eq_top_iff, ← iSup_iInf_eigenspace_eq_top_of_iSup_eigenspace_eq_top g
    (fun y z _ => commute_toLinearMap_k y z) htop]
  -- An eigenvalue that is not in `±q^ℤ` has no eigenvectors, as the eigenspaces are independent.
  have hχ {χ : Y → K} {m : M} (hm : m ∈ ⨅ y, (g y).eigenspace (χ y)) (hm0 : m ≠ 0) (y : Y) :
      ∃ (ε : ℤˣ) (n : ℤ), χ y = ((ε : ℤ) : K) * q ^ n := by
    obtain ⟨⟨ε, n⟩, -, hp⟩ := End.exists_ne_bot_and_eq_of_iSup_eq_top
      (W := fun p : ℤˣ × ℤ => (g y).eigenspace (((p.1 : ℤ) : K) * q ^ p.2))
      (by rw [iSup_prod]; exact h y) (fun _ => le_rfl) hm0
      (End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hm y))
    exact ⟨ε, n, hp.symm⟩
  refine iSup_le fun χ m hm => ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · exact zero_mem _
  have hmχ (y : Y) : k D q y • m = χ y • m :=
    End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hm y)
  obtain ⟨σ, lam, -, hmem⟩ := exists_mem_signedWeightSpace hq hm0 hmχ (hχ hm hm0)
  exact Submodule.mem_iSup_of_mem σ (Submodule.mem_iSup_of_mem lam hmem)

/-- **The decomposition into sign components.** At a generic parameter in characteristic different
from two, a finite-dimensional module on which every `K_y` acts diagonalizably with eigenvalues in
`±q^ℤ` is the direct sum of its sign components. -/
theorem isInternal_signComponent [DecidableEq (Multiplicative Y →* ℤˣ)] [NeZero (2 : K)]
    [Module.Finite K M] (hq : IsGenericQuantumParameter q)
    (h : ∀ y, ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤) :
    DirectSum.IsInternal (signComponent D q M) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_signComponent hq) ?_
  rw [← Submodule.restrictScalars_eq_top_iff K, Submodule.restrictScalars_iSup]
  simpa only [restrictScalars_signComponent] using iSup_signedWeightSpace_eq_top hq h

end Eigenvector

end TauCeti.QuantizedEnvelopingAlgebra
