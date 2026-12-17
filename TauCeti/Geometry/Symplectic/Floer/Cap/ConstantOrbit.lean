/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.ConleyZehnder.Manifold
import TauCeti.Geometry.Symplectic.ExistsCompatible
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The grading of constant capped orbits

A constant one-periodic orbit `x` of a time-dependent vector field, sitting at a zero `p` of the
field, is capped by the constant disc at `p`. Its cap class with the orientation of discs is
`TauCeti.Floer.OrbitCapClass.const`, the class of the constant smooth based cap
(`TauCeti.Floer.isSmoothBasedCap_orbitLoop_const`). Along the constant disc the tangent bundle is
framed by the identity of `T_p M`, so for the Hamiltonian vector fields of a symplectic form `σ`
the Conley–Zehnder index of the capped orbit `⟨x, const⟩` is the Conley–Zehnder index of the path
`t ↦ dφ_{0,t}(p)` of linear symplectic maps of the single symplectic vector space `(T_p M, σ_p)`
(`TauCeti.Floer.CappedOrbit.conleyZehnderIndex_const`), by
`TauCeti.Floer.IsSmoothBasedCap.conleyZehnderIndex_const`.

This fixes the normalization of the grading `μ` of capped Hamiltonian Floer theory on a closed
symplectic manifold `(M, σ)` of dimension `2 n`. Let `F` be a Morse function on `M`. For small
`ε > 0` every contractible one-periodic orbit of the autonomous Hamiltonian `ε F` is the constant
orbit at a critical point `p` of `F`, and the capped orbit `⟨p, const⟩` has the grading

`μ(p, const) = n - ind_p(F)`

(`TauCeti.Floer.CappedOrbit.exists_pos_forall_grading_const_eq_sub_manifoldMorseIndex`), by the
computation of the linearized flow at a nondegenerate critical point
(`exists_pos_forall_conleyZehnderIndex_eq_sub_manifoldMorseIndex` in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`).
So the minimum of `F` has grading `n` and the maximum grading `-n`, and for every `j` the constant
capped orbits of grading `n - j` are as many as the critical points of `F` of index `j`
(`TauCeti.Floer.CappedOrbit.exists_pos_forall_encard_grading_const_eq_criticalCount`). With the
recapping law `μ(B +ᵥ q) = μ(q) + 2 c₁(B)` (`TauCeti.Floer.CappedOrbit.grading_vadd`) this
determines the grading of every capped orbit of `ε F`: the generator `⟨p, B +ᵥ const⟩` has
grading `n - ind_p(F) + 2 c₁(B)`, and on a path-connected `M` the capped orbits of grading `i` are
as many as the pairs `(p, B)` of a critical point and a class of the period group with
`n - ind_p(F) + 2 c₁(B) = i`
(`TauCeti.Floer.CappedOrbit.exists_pos_forall_encard_grading_eq_encard`).

The grading is Tau Ceti's coordinate-free Conley–Zehnder index, read in bases in which the
symplectic form has the matrix `J`; this is the opposite sign to the index in the complex
coordinates of `ℂⁿ`, in which the same grading is written `μ = -CZ`.

## Main definitions

* `TauCeti.Floer.OrbitCapClass.const`: the cap class of the constant disc of a constant orbit.

## Main results

* `TauCeti.Floer.isSmoothBasedCap_orbitLoop_const`: the constant disc is a smooth based cap of the
  loop of a constant orbit.
* `TauCeti.Floer.OrbitCapClass.toSphericalCapClass_const`: its cap class.
* `TauCeti.Floer.CappedOrbit.conleyZehnderIndex_const`: the Conley–Zehnder index of a constant
  orbit capped by the constant disc is that of its linearized flow on one tangent space.
* `TauCeti.Floer.CappedOrbit.exists_pos_forall_grading_const_eq_sub_manifoldMorseIndex`:
  the normalization `μ = n - ind_p(F)` at the constant orbits of a small Morse Hamiltonian.
* `TauCeti.Floer.CappedOrbit.exists_pos_forall_encard_grading_const_eq_criticalCount`: the number
  of constant capped orbits of grading `n - j` is the number of critical points of index `j`.
* `TauCeti.Floer.CappedOrbit.exists_pos_forall_encard_grading_eq_encard`: the number of capped
  orbits of grading `i`, with all their cap classes, is the number of pairs `(p, B)` with
  `n - ind_p(F) + 2 c₁(B) = i`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Conley–Zehnder index of the constant orbits of a
  small Morse function).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Section 12.1 (the grading of capped periodic orbits and its normalization).
-/

public section

noncomputable section

open Set Module AlgebraicTopology HomotopyGroup
-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
open scoped Manifold Topology

namespace TauCeti.Floer

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {X : ℝ → (x : M) → TangentSpace I x}

/-- **The constant cap of a constant orbit.** If a contractible `1`-periodic solution `x` stays at
`x 0`, the constant map at `x 0` is a smooth based cap of its loop. -/
theorem isSmoothBasedCap_orbitLoop_const {x : contractiblePeriodicSolutions X 1}
    (hx : ∀ t, x.val t = x.val 0) : IsSmoothBasedCap I (orbitLoop x) fun _ ↦ x.val 0 :=
  ⟨contMDiff_const, fun _ ↦ rfl, fun t ↦ ((orbitLoop_apply x t).trans (hx t)).symm, fun _ ↦ rfl,
    fun _ ↦ rfl⟩

variable (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ)

/-- The **constant cap class** of a contractible `1`-periodic solution `x` that stays at `x 0`: the
cap class of the constant disc at `x 0` (`TauCeti.Floer.isSmoothBasedCap_orbitLoop_const`). -/
def OrbitCapClass.const {x : contractiblePeriodicSolutions X 1} (hx : ∀ t, x.val t = x.val 0) :
    OrbitCapClass ω c x :=
  OrbitCapClass.toSphericalCapClass.symm
    (SphericalCapClass.mk ω c (isSmoothBasedCap_orbitLoop_const hx).homotopyClass)

/-- The defining equation of `TauCeti.Floer.OrbitCapClass.const`. -/
theorem OrbitCapClass.const_def {x : contractiblePeriodicSolutions X 1}
    (hx : ∀ t, x.val t = x.val 0) :
    OrbitCapClass.const ω c hx = OrbitCapClass.toSphericalCapClass.symm
      (SphericalCapClass.mk ω c (isSmoothBasedCap_orbitLoop_const hx).homotopyClass) :=
  (rfl)

/-- The constant cap class of a constant orbit is the class of the raw cap of the constant disc. -/
@[simp]
theorem OrbitCapClass.toSphericalCapClass_const {x : contractiblePeriodicSolutions X 1}
    (hx : ∀ t, x.val t = x.val 0) :
    OrbitCapClass.toSphericalCapClass (OrbitCapClass.const ω c hx) =
      SphericalCapClass.mk ω c (isSmoothBasedCap_orbitLoop_const hx).homotopyClass := by
  rw [OrbitCapClass.const_def, Equiv.apply_symm_apply]

namespace CappedOrbit

variable {ω c} [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [SigmaCompactSpace M] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  (hc : ∀ y a, c (hurewiczIntHom M y 1 a) = hσ.isNondegenerate.firstChernHom y a)

/-- **The index of a constant capped orbit.** Let `x` be a contractible `1`-periodic orbit of the
Hamiltonian vector fields `X t` of `Ham t` that stays at the point `p = x 0`. The Conley–Zehnder
index of `x` capped by the constant disc is the Conley–Zehnder index of the path `t ↦ dφ_{0,t}(p)`,
`t ∈ [0, 1]`, of linear symplectic maps of `(T_p M, σ_p)`, read on the model space `E` of `T_p M`
as any path `Ψ` with `Ψ(t) = dφ_{0,t}(p)`. -/
theorem conleyZehnderIndex_const
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {Ham : ℝ → M → ℝ} (hXH : ∀ t, σ.IsHamiltonianVectorField (Ham t) (X t))
    (hHam : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t)) {x : contractiblePeriodicSolutions X 1}
    (hx : ∀ t, x.val t = x.val 0) {A B : E →L[ℝ] E} (Ψ : Path A B)
    (hΨ : ∀ t v w, hσ.isNondegenerate.symplecticFormAt (x.val 0) (Ψ t v) (Ψ t w) =
      hσ.isNondegenerate.symplecticFormAt (x.val 0) v w)
    (hΨt : ∀ t : unitInterval, Ψ t = mfderiv I I (timeDependentFlowOf X 0 t) (x.val 0)) :
    conleyZehnderIndex hX hσ hXH hHam hc ⟨x, OrbitCapClass.const ω c hx⟩ =
      SymplecticForm.conleyZehnderIndex (V := E)
        (hσ.isNondegenerate.symplecticFormAt (x.val 0)) Ψ hΨ := by
  rw [OrbitCapClass.const_def, conleyZehnderIndex_mk_homotopyClass]
  exact IsSmoothBasedCap.conleyZehnderIndex_const hσ.isNondegenerate _ _ _ Ψ hΨ fun t v ↦
    (DFunLike.congr_fun (hΨt t) v).trans (orbitLinearizedFlow_apply _ x t v).symm

/-- **The normalization of the grading.** Let `σ` be a symplectic form on a compact boundaryless
manifold `M` of dimension `2 n`, and `F` a Morse function on `M`. There is `ε₀ > 0` such that for
`0 < ε ≤ ε₀` and Hamiltonian vector fields `X t` of the autonomous Hamiltonian `Ham t = ε F`, every
contractible `1`-periodic orbit `x` of `X` stays at a critical point `p = x 0` of `F`, and `x`
capped by the constant disc has the grading `n - ind_p(F)`. -/
theorem exists_pos_forall_grading_const_eq_sub_manifoldMorseIndex [CompactSpace M] {F : M → ℝ}
    (hF : IsMorse I F) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {X : ℝ → (x : M) → TangentSpace I x}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
        {Ham : ℝ → M → ℝ} (hXH : ∀ t, σ.IsHamiltonianVectorField (Ham t) (X t))
        (hHam : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t)), (∀ t, Ham t = ε • F) →
        ∀ x : contractiblePeriodicSolutions X 1, ∃ hx : ∀ t, x.val t = x.val 0,
          x.val 0 ∈ criticalPoints I F ∧
            grading hX hσ hXH hHam hc ⟨x, OrbitCapClass.const ω c hx⟩ =
              ((finrank ℝ E / 2 : ℕ) : ℤ) - manifoldMorseIndex I F (x.val 0) := by
  have h := hσ.isNondegenerate
  have hF3 : ContMDiff I 𝓘(ℝ) 3 F := hF.contMDiff.of_le (by norm_num)
  -- For small `ε` the orbits of `ε F` are the constant orbits at critical points, and these are
  -- nondegenerate with linearized flow of index `n - ind`.
  obtain ⟨ε₀, hε₀, hper⟩ :=
    h.exists_pos_forall_periodicSolutions_hamiltonianVectorField_smul_eq_image_criticalPoints
      (hF3.of_le (by norm_num))
  obtain ⟨ε₁, hε₁, hind⟩ := h.exists_pos_forall_conleyZehnderIndex_eq_sub_manifoldMorseIndex hF
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun ε hε hεle X hX Ham hXH hHam hHamε x ↦ ?_⟩
  -- The Hamiltonian is `ε F` and its vector field is `X_{ε F}`.
  obtain rfl : Ham = fun _ ↦ ε • F := funext hHamε
  obtain rfl := h.forall_isHamiltonianVectorField_iff_eq.1 hXH
  have hxper := contractiblePeriodicSolutions_subset x.property
  -- The orbit is the constant orbit at a critical point.
  obtain ⟨q, -, hqx⟩ := (hper ε hε (hεle.trans (min_le_left _ _))) ▸ hxper
  have hx : ∀ t, x.val t = x.val 0 := fun t ↦ by rw [← hqx]
  obtain ⟨hmem, hnd, hΨind⟩ := hind ε hε (hεle.trans (min_le_right _ _)) x.val hxper
  refine ⟨hx, hmem, ?_⟩
  have hcrit := mem_criticalPoints.1 hmem
  -- The path of linearized flows at the critical point.
  obtain ⟨B, Ψ, hΨt⟩ := h.exists_path_mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul hF3
    hcrit ε
  have hΨ := h.symplecticFormAt_mfderiv_timeDependentFlowOf_hamiltonianVectorField_smul hF3 hcrit ε
  have hΨσ : ∀ (t : unitInterval) v w, h.symplecticFormAt (x.val 0) (Ψ t v) (Ψ t w) =
      h.symplecticFormAt (x.val 0) v w := fun t v w ↦ by rw [hΨt]; exact hΨ t v w
  -- The dimension `2 n` of `M` is even.
  have hev : 2 ∣ finrank ℝ E :=
    even_iff_two_dvd.1 (SymplecticForm.even_finrank (V := E) (h.symplecticFormAt (x.val 0)))
  have hgr := grading_eq_conleyZehnderIndex hX hσ hXH hHam hc ⟨x, OrbitCapClass.const ω c hx⟩ hnd
  rw [conleyZehnderIndex_const hσ hc hX hXH hHam hx Ψ hΨσ hΨt, hΨind Ψ hΨσ hΨt] at hgr
  have h2 : ((finrank ℝ E / 2 : ℕ) : ℝ) = (finrank ℝ E : ℝ) / 2 := Nat.cast_div hev (by norm_num)
  have hgr' : ((grading hX hσ hXH hHam hc ⟨x, OrbitCapClass.const ω c hx⟩ : ℤ) : ℝ) =
      ((((finrank ℝ E / 2 : ℕ) : ℤ) - manifoldMorseIndex I F (x.val 0) : ℤ) : ℝ) := by
    rw [hgr, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, h2]
  exact_mod_cast hgr'

/-- **The graded count of the constant capped orbits of a small Morse Hamiltonian.** Let `σ` be a
symplectic form on a compact boundaryless manifold `M` of dimension `2 n`, and `F` a Morse function
on `M`. There is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and Hamiltonian vector fields `X t` of the
autonomous Hamiltonian `Ham t = ε F`, for every `j`, the contractible `1`-periodic orbits of `X`
capped by the constant disc with grading `n - j` are as many as the critical points of `F` of
Morse index `j`. So the generators of grading `k` of the Floer complex of `ε F` with constant caps
are counted by the critical points of index `n - k`. -/
theorem exists_pos_forall_encard_grading_const_eq_criticalCount [CompactSpace M] {F : M → ℝ}
    (hF : IsMorse I F) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {X : ℝ → (x : M) → TangentSpace I x}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
        {Ham : ℝ → M → ℝ} (hXH : ∀ t, σ.IsHamiltonianVectorField (Ham t) (X t))
        (hHam : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t)), (∀ t, Ham t = ε • F) → ∀ j : ℕ,
        {x : contractiblePeriodicSolutions X 1 | ∃ hx : ∀ t, x.val t = x.val 0,
          grading hX hσ hXH hHam hc ⟨x, OrbitCapClass.const ω c hx⟩ =
            ((finrank ℝ E / 2 : ℕ) : ℤ) - j}.encard = criticalCount I F j := by
  obtain ⟨ε₀, hε₀, hgr⟩ := exists_pos_forall_grading_const_eq_sub_manifoldMorseIndex hσ hc hF
  refine ⟨ε₀, hε₀, fun ε hε hεle X hX Ham hXH hHam hHamε j ↦ ?_⟩
  have hgrε := hgr ε hε hεle hX hXH hHam hHamε
  -- For small `ε` every orbit is constant, so an orbit is determined by its starting point.
  have hinj : Function.Injective fun x : contractiblePeriodicSolutions X 1 ↦ x.val 0 :=
    fun x y hxy ↦ by
      obtain ⟨hx, -⟩ := hgrε x
      obtain ⟨hy, -⟩ := hgrε y
      exact Subtype.ext <| funext fun t ↦ by
        rw [hx, hy]
        exact hxy
  rw [criticalCount_def, ← hinj.injOn.encard_image]
  congr 1
  ext p
  constructor
  · rintro ⟨x, ⟨hx, hxj⟩, rfl⟩
    obtain ⟨_, hmem, hxind⟩ := hgrε x
    refine ⟨hmem, ?_⟩
    rw [hxj] at hxind
    exact_mod_cast (sub_right_inj.1 hxind).symm
  · rintro ⟨hp, rfl⟩
    -- The constant loop at a critical point is a contractible `1`-periodic orbit of `X = X_{ε F}`.
    have hmem : (fun _ : ℝ ↦ p) ∈ contractiblePeriodicSolutions X 1 := by
      obtain rfl : Ham = fun _ ↦ ε • F := funext hHamε
      obtain rfl := hσ.isNondegenerate.forall_isHamiltonianVectorField_iff_eq.1 hXH
      exact hσ.isNondegenerate.const_mem_contractiblePeriodicSolutions_hamiltonianVectorField_smul
        hε.ne' hp
    obtain ⟨hx, -, hxind⟩ := hgrε ⟨_, hmem⟩
    exact ⟨⟨_, hmem⟩, ⟨hx, hxind⟩, rfl⟩

variable [PathConnectedSpace M] in
/-- **The graded count of all capped orbits of a small Morse Hamiltonian.** Let `σ` be a symplectic
form on a compact connected boundaryless manifold `M` of dimension `2 n`, and `F` a Morse function
on `M`. There is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and Hamiltonian vector fields `X t` of the
autonomous Hamiltonian `Ham t = ε F`, for every integer `i`, the capped contractible `1`-periodic
orbits of `X` of grading `i` are as many as the pairs `(p, B)` of a critical point `p` of `F` and a
class `B` of the period group with `n - ind_p(F) + 2 c₁(B) = i`. The capped orbit corresponding to
`(p, B)` is the constant orbit at `p` capped by the constant disc recapped by `B`. -/
theorem exists_pos_forall_encard_grading_eq_encard [CompactSpace M] {F : M → ℝ}
    (hF : IsMorse I F) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {X : ℝ → (x : M) → TangentSpace I x}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
        {Ham : ℝ → M → ℝ} (hXH : ∀ t, σ.IsHamiltonianVectorField (Ham t) (X t))
        (hHam : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t)), (∀ t, Ham t = ε • F) → ∀ i : ℤ,
        {p : CappedOrbit ω c X | grading hX hσ hXH hHam hc p = i}.encard =
          {q : M × SphericalPeriodGroup ω c | q.1 ∈ criticalPoints I F ∧
            ((finrank ℝ E / 2 : ℕ) : ℤ) - manifoldMorseIndex I F q.1 +
              PeriodGroup.degree _ _ q.2 = i}.encard := by
  obtain ⟨ε₀, hε₀, hgr⟩ := exists_pos_forall_grading_const_eq_sub_manifoldMorseIndex hσ hc hF
  refine ⟨ε₀, hε₀, fun ε hε hεle X hX Ham hXH hHam hHamε i ↦ ?_⟩
  have hgrε := hgr ε hε hεle hX hXH hHam hHamε
  -- For small `ε` every orbit `x` is constant. Send the capped orbit `⟨x, q⟩` to the point `x 0`
  -- and the class `q -ᵥ const` by which `q` differs from the constant cap.
  let φ : CappedOrbit ω c X → M × SphericalPeriodGroup ω c :=
    fun p ↦ (p.1.val 0, p.2 -ᵥ OrbitCapClass.const ω c (hgrε p.1).fst)
  have hφ (p : CappedOrbit ω c X) : grading hX hσ hXH hHam hc p =
      ((finrank ℝ E / 2 : ℕ) : ℤ) - manifoldMorseIndex I F (φ p).1 +
        PeriodGroup.degree _ _ (φ p).2 := by
    obtain ⟨x, q⟩ := p
    -- Write `q` as `(q -ᵥ const) +ᵥ const` and apply the recapping law.
    conv_lhs => rw [← vsub_vadd q (OrbitCapClass.const ω c (hgrε x).fst)]
    rw [grading_vadd, (hgrε x).snd.2]
  have hinj : Function.Injective φ := by
    rintro ⟨x, q⟩ ⟨y, r⟩ h
    obtain ⟨h₀, hqr⟩ := Prod.mk.inj h
    -- Constant orbits with the same starting point are equal.
    obtain rfl : x = y := Subtype.ext <| funext fun t ↦ by
      rw [(hgrε x).fst t, (hgrε y).fst t]
      exact h₀
    obtain rfl : q = r := vsub_left_cancel hqr
    rfl
  rw [← hinj.injOn.encard_image]
  congr 1
  ext ⟨m, B⟩
  constructor
  · rintro ⟨p, hp, hpq⟩
    rw [← hpq]
    exact ⟨(hgrε p.1).snd.1, (hφ p).symm.trans hp⟩
  · rintro ⟨hm, hmi⟩
    -- The constant loop at a critical point is a contractible `1`-periodic orbit of `X = X_{ε F}`.
    have hmem : (fun _ : ℝ ↦ m) ∈ contractiblePeriodicSolutions X 1 := by
      obtain rfl : Ham = fun _ ↦ ε • F := funext hHamε
      obtain rfl := hσ.isNondegenerate.forall_isHamiltonianVectorField_iff_eq.1 hXH
      exact hσ.isNondegenerate.const_mem_contractiblePeriodicSolutions_hamiltonianVectorField_smul
        hε.ne' hm
    refine ⟨⟨⟨_, hmem⟩, B +ᵥ OrbitCapClass.const ω c (hgrε ⟨_, hmem⟩).fst⟩, ?_, ?_⟩
    · rw [mem_ofPred_eq, hφ]
      simpa [φ, vadd_vsub] using hmi
    · simp [φ, vadd_vsub]

end CappedOrbit

end TauCeti.Floer
