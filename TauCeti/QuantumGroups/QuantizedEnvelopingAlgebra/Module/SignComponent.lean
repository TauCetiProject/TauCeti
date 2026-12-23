/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Signed
import TauCeti.Algebra.Module.Submodule.RestrictScalars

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
  induction u using induction generalizing m with
  | algebraMap' c =>
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ _ hm
  | e i => exact key _ _ (fun _ _ hm => e_smul_mem_signedWeightSpace hm i) hm
  | f i => exact key _ _ (fun _ _ hm => f_smul_mem_signedWeightSpace hm i) hm
  | k y => exact key _ id (fun _ _ hm => k_smul_mem_signedWeightSpace hm y) hm
  | add u v hu hv =>
    rw [add_smul]
    exact add_mem (hu hm) (hv hm)
  | mul u v hu hv =>
    rw [mul_smul]
    exact hu (hv hm)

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

/-- The sign component `M^σ` contains every signed submodule of sign `σ`. -/
theorem le_signComponent {S : Submodule (QuantizedEnvelopingAlgebra D q) M}
    (hS : IsSignedWeightModule D q S σ) : S ≤ signComponent D q M σ := fun m hm => by
  have h : (⟨m, hm⟩ : S) ∈ ⨆ lam : X, signedWeightSpace D q S σ lam :=
    (isSignedWeightModule_iff.mp hS).symm ▸ Submodule.mem_top
  have key : ⨆ lam : X, signedWeightSpace D q S σ lam ≤
      ((signComponent D q M σ).restrictScalars K).comap (S.subtype.restrictScalars K) :=
    iSup_le fun lam x hx =>
      mem_signComponent_of_mem_signedWeightSpace (map_mem_signedWeightSpace S.subtype hx)
  exact key h

/-- At a generic parameter in characteristic different from two, the sign components are
independent. -/
theorem iSupIndep_signComponent [NeZero (2 : K)] (hq : IsGenericQuantumParameter q) :
    iSupIndep (signComponent D q M) := by
  rw [← Submodule.iSupIndep_restrictScalars_iff K]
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

omit [DecidableEq ι] in
/-- A function `Y → K` that is multiplicative, with values in `±q^ℤ`, has the form
`y ↦ σ(y) q^⟨λ, y⟩`, for generic `q`. -/
private theorem exists_eq_sign_mul_zpow_pairing (hq : IsGenericQuantumParameter q) {χ : Y → K}
    (hadd : ∀ y z, χ (y + z) = χ y * χ z)
    (hχ : ∀ y, ∃ (ε : ℤˣ) (n : ℤ), χ y = ((ε : ℤ) : K) * q ^ n) :
    ∃ (σ : Multiplicative Y →* ℤˣ) (lam : X),
      ∀ y, χ y = ((σ (.ofAdd y) : ℤ) : K) * q ^ D.pairing lam y := by
  -- It suffices to choose signs and exponents that are additive in `y`.
  suffices h : ∃ (ε : Y → ℤˣ) (n : Y → ℤ), (∀ y z, ε (y + z) = ε y * ε z) ∧
      (∀ y z, n (y + z) = n y + n z) ∧ ∀ y, χ y = ((ε y : ℤ) : K) * q ^ n y by
    obtain ⟨ε, n, hε, hn, h⟩ := h
    obtain ⟨lam, hlam⟩ := (LinearMap.IsPerfPair.bijective_left D.pairing).surjective
      (AddMonoidHom.mk' n hn).toIntLinearMap
    exact ⟨MonoidHom.mk' (fun y => ε y.toAdd) fun _ _ => hε _ _, lam, fun y => by
      rw [h y, hlam]; rfl⟩
  choose ε n h using hχ
  by_cases h2 : (2 : K) = 0
  · -- In characteristic two every sign acts as `1`.
    have h1 (δ : ℤˣ) : ((δ : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or δ with rfl | rfl
      · simp
      · simpa [neg_eq_iff_add_eq_zero, one_add_one_eq_two] using h2
    simp_rw [h1, one_mul] at h
    exact ⟨1, n, fun _ _ => by simp, fun y z => hq.zpow_injective <| by
      beta_reduce
      rw [← h, hadd, h, h, zpow_add₀ hq.ne_zero], fun y => by simp [h y]⟩
  · have : NeZero (2 : K) := ⟨h2⟩
    have key (y z : Y) : ε (y + z) = ε y * ε z ∧ n (y + z) = n y + n z :=
      hq.units_mul_zpow_inj.mp <| by
        rw [← h, hadd, h, h, Units.val_mul, Int.cast_mul, zpow_add₀ hq.ne_zero]
        ring
    exact ⟨ε, n, fun y z => (key y z).1, fun y z => (key y z).2, h⟩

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

/-- **A finite-dimensional module on which every `K_y` acts diagonalizably with eigenvalues in
`±q^ℤ` is spanned by its signed weight spaces**, for generic `q`. -/
theorem iSup_signedWeightSpace_eq_top [Module.Finite K M] (hq : IsGenericQuantumParameter q)
    (h : ∀ y, ⨆ (ε : ℤˣ) (n : ℤ),
      End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (((ε : ℤ) : K) * q ^ n) = ⊤) :
    ⨆ (σ : Multiplicative Y →* ℤˣ) (lam : X), signedWeightSpace D q M σ lam = ⊤ := by
  let g : Y → End K M := fun y => DistribSMul.toLinearMap K M (k D q y)
  have hcomm : Pairwise fun y z => Commute (g y) (g z) := fun y z _ => LinearMap.ext fun m => by
    simp [g, ← mul_smul, add_comm]
  have htop (y : Y) : ⨆ μ, (g y).eigenspace μ = ⊤ := top_le_iff.mp <|
    (h y).ge.trans <| iSup₂_le fun ε n => le_iSup (g y).eigenspace _
  rw [eq_top_iff, ← iSup_iInf_eigenspace_eq_top_of_iSup_eigenspace_eq_top g hcomm htop]
  -- An eigenvalue that is not in `±q^ℤ` has no eigenvectors, as the eigenspaces are independent.
  have hχ {χ : Y → K} {m : M} (hm : m ∈ ⨅ y, (g y).eigenspace (χ y)) (hm0 : m ≠ 0) (y : Y) :
      ∃ (ε : ℤˣ) (n : ℤ), χ y = ((ε : ℤ) : K) * q ^ n := by
    have hset : ⨆ μ ∈ Set.range fun p : ℤˣ × ℤ => ((p.1 : ℤ) : K) * q ^ p.2,
        (g y).eigenspace μ = ⊤ := by
      rw [iSup_range, iSup_prod]
      exact h y
    obtain ⟨⟨ε, n⟩, hp⟩ := (g y).eigenspaces_iSupIndep.mem_of_biSup_eq_top hset
      ((Submodule.ne_bot_iff _).mpr ⟨m, (Submodule.mem_iInf _).mp hm y, hm0⟩)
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
  exact iSup_signedWeightSpace_eq_top hq h

end Eigenvector

end TauCeti.QuantizedEnvelopingAlgebra
