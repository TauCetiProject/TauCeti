/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Continuation.AlmostComplex
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Connecting
public import TauCeti.Geometry.Symplectic.Floer.OrbitDegree
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod.Map
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Index
import TauCeti.Geometry.Symplectic.Floer.Continuation.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The matrix of the mod-two continuation map

Let `(V, ω)` be a finite-dimensional symplectic vector space, let `(J, K_s, K_t)` be Floer data on
the cylinder, meant to interpolate between the data of two Hamiltonians `H₋` and `H₊` (the
definition does not require this), and let `B` be a subset of `V`. The matrix
`TauCeti.SymplecticForm.continuationMatrix` has its rows indexed by the one-periodic orbits of
`H₋` in `B` (`TauCeti.SymplecticForm.periodicOrbitsIn`) and its columns by those of `H₊`. Its entry
at `(x₋, x₊)` is the number modulo two of the Floer cylinders from `x₋` to `x₊` with values in `B`
(`TauCeti.SymplecticForm.connectingCylinderSet`) if the two orbits have the same Conley–Zehnder
index, and zero otherwise. A row vector `f` of coefficients of the orbits of `H₋` is mapped to the
row vector `f ᵥ* M`. This is the continuation map on the generators of the mod-two Floer complexes.

For every choice of data, a nonzero entry joins orbits of the same Conley–Zehnder index
(`TauCeti.SymplecticForm.orbitConleyZehnderIndex_eq_of_continuationMatrix_ne_zero`). If the data
are `(J_t, 0, H_t)`, independent of `s`, it joins orbits with the same loop
(`TauCeti.SymplecticForm.coe_eq_coe_of_continuationMatrix_comp_snd_ne_zero`). The other results are
about data `(J, 0, H_{(s, t)})` that are smooth, of period one in `t`, and equal to
`(J₋, H₋)` and `(J₊, H₊)` near the ends, and about a compact set `B`.

* **Action.** Let `J` be tamed by `ω` on `B`. If `-∂_s H_{(s, t)} ≤ b(s, t)` on `B`, where `b` is
  integrable on `ℝ × [0, 1]`, the continuation map sends the vectors supported on the orbits of
  action at least `a` to vectors supported on the orbits of action at least `a - ∫ b`
  (`sub_integral_le_hamiltonianAction_of_vecMul_continuationMatrix_ne_zero`, in the namespace
  `TauCeti.SymplecticForm`). For a homotopy that is monotone on `B`, `0 ≤ ∂_s H_{(s, t)}`, there is
  no shift (`hamiltonianAction_le_of_continuationMatrix_ne_zero_of_monotone`, in the same
  namespace). For a homotopy `H_{(s, t)} = K_{β(s)}(t, ·)` along a path `K_ϑ` from
  `H₋` to `H₊`, with `β` nondecreasing from `0` to `1`, the shift is `∫₀¹ k` if
  `-∂_ϑ K_ϑ(t, ·) ≤ k(t)` on `B`, whatever `β` is
  (`hamiltonianAction_le_add_integral_of_continuationMatrix_reparam_ne_zero`, in the namespace
  `TauCeti.SymplecticForm`). For the linear homotopy from `H₋` to `H₊` it is `∫₀¹ h` if
  `H₋_t - H₊_t ≤ h(t)` on `B` for `t ∈ [0, 1]`, where `h` is integrable on `[0, 1]`
  (`hamiltonianAction_le_add_integral_of_continuationMatrix_continuationHomotopy_ne_zero`, in the
  namespace `TauCeti.SymplecticForm`). For the path `ϑ ↦ H + ϑ c(t)` from `H` to `H + c(t)`, with
  `J` independent of `s` and under the assumptions below, both bounds are attained, with
  `h = k = -c`: see `TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix.AddConst`.

The results below assume moreover that `V` is a complex inner product space with
`ω = Im ⟪·, ·⟫`, that `J` is compatible with `ω`, that the suspended Hamiltonian vector fields of
`H₋` and `H₊` (`TauCeti.SymplecticForm.timeDependentHamiltonianSuspension`) are globally Lipschitz,
that the one-periodic orbits of `H₋` and `H₊` in `B` are nondegenerate, and that the data are
regular: the linearized operators of the Floer cylinders in `B`, and of the nonstationary connecting
trajectories in `B` for the data of the two ends, are surjective.

* **Finiteness.** The cylinders counted by an entry are finite in number
  (`TauCeti.SymplecticForm.finite_connectingCylinderSet_of_orbitConleyZehnderIndex_eq`, and in
  terms of the degree `TauCeti.SymplecticForm.finite_connectingCylinderSet_of_floerDegree_eq`).
* **Degree.** A cylinder does not lower the degree
  (`TauCeti.SymplecticForm.floerDegree_le_of_nonempty_connectingCylinderSet`). This holds for data
  `(J, K_s, K_t)`, and needs regularity only for the cylinders and nondegeneracy only for the two
  orbits that the cylinder joins. If `J` has period one in `t` as well, the linearized operator of a
  regular cylinder on `W^{1,q}`, for `2 ≤ q < ∞`, is Fredholm and onto with index the difference of
  the degrees (`TauCeti.SymplecticForm.`
  `isFredholm_floerSobolevOperator_and_surjective_and_index_eq_of_mem_connectingCylinderSet`).
* **Constant homotopy.** For data `(J_t, 0, H_t)` that do not depend on `s`, the matrix is the
  identity (`TauCeti.SymplecticForm.continuationMatrix_comp_snd_eq_one`): a nonstationary Floer
  trajectory raises the index, so only the stationary cylinders over the orbits are counted. Here
  regularity is needed only for the nonstationary connecting trajectories.

The action `TauCeti.SymplecticForm.hamiltonianAction` is the negative of the action functional for
which Floer trajectories are negative gradient lines. In terms of the latter, the vectors supported
on action at most `c` are sent to vectors supported on action at most `c + ∫ b`.

Only cylinders with values in `B` are counted, so the matrix is meant for a compact set `B` that
satisfies an a priori bound: every finite-energy cylinder between orbits in `B` has its values in
`B`. The results here do not assume the bound. Under the assumptions of the finiteness result
above (`ω = Im ⟪·, ·⟫`, nondegenerate orbits and regular data), for data `(J, 0, H)` that are
cylindrical near the ends, the matrix commutes with the Floer differentials exactly when certain
numbers of once-broken cylinders are even
(`floerMatrix_mul_continuationMatrix_eq_iff`, in the namespace `TauCeti.SymplecticForm`). Their
evenness, for which an a priori bound is needed, is proved in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Gluing.ChainMap`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on the action filtration.
-/

public section

open Filter Function MeasureTheory Real Set
open scoped Matrix NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open scoped Classical in
/-- **The matrix of the mod-two continuation map** of Floer data `(J, K_s, K_t)` from the
Hamiltonian `H₋` to the Hamiltonian `H₊`, for solutions with values in `B`. The rows are indexed by
the one-periodic orbits of `H₋` in `B` and the columns by those of `H₊`. The entry at `(x, y)` is
the number modulo two of the Floer cylinders in `B` from `x` to `y` if `x` and `y` have the same
Conley–Zehnder index, and zero otherwise. The data `(J, K_s, K_t)` are not required to interpolate
between `H₋` and `H₊`. The count is `Nat.card`, which is zero for an infinite set; under the
hypotheses of `finite_connectingCylinderSet_of_orbitConleyZehnderIndex_eq` the set is finite. -/
noncomputable def continuationMatrix (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : ℝ × ℝ → V → ℝ) {Hm Hp : ℝ → V → ℝ}
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp)) (B : Set V) :
    Matrix (ω.periodicOrbitsIn Hm B) (ω.periodicOrbitsIn Hp B) (ZMod 2) :=
  Matrix.of fun x y ↦
    if ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) =
      ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y)
    then (Nat.card (ω.connectingCylinderSet J Ks Kt B x y) : ZMod 2) else 0

variable {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {Hm Hp : ℝ → V → ℝ} {hHm : ContDiff ℝ 2 (uncurry Hm)}
  {hHp : ContDiff ℝ 2 (uncurry Hp)} {B : Set V}

/-- Between orbits of the same Conley–Zehnder index, the continuation matrix counts the Floer
cylinders modulo two. -/
theorem continuationMatrix_apply_of_eq {x y}
    (h : ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) =
      ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y)) :
    ω.continuationMatrix J Ks Kt hHm hHp B x y =
      Nat.card (ω.connectingCylinderSet J Ks Kt B x y) := by
  rw [continuationMatrix, Matrix.of_apply, ite_eq_left h]

/-- Between orbits of different Conley–Zehnder indices, the entry of the continuation matrix is
zero. -/
theorem continuationMatrix_apply_of_ne {x y}
    (h : ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) ≠
      ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y)) :
    ω.continuationMatrix J Ks Kt hHm hHp B x y = 0 := by
  rw [continuationMatrix, Matrix.of_apply, ite_eq_right h]

/-- **The continuation map preserves the degree.** A nonzero entry of the continuation matrix joins
orbits of the same Conley–Zehnder index. -/
theorem orbitConleyZehnderIndex_eq_of_continuationMatrix_ne_zero {x y}
    (h : ω.continuationMatrix J Ks Kt hHm hHp B x y ≠ 0) :
    ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) =
      ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y) := by
  by_contra hne
  exact h (continuationMatrix_apply_of_ne hne)

/-- A nonzero entry of the continuation matrix joins orbits of the same degree
`TauCeti.SymplecticForm.floerDegree`. No nondegeneracy is needed, since the degree is the floor of
the Conley–Zehnder index. -/
theorem floerDegree_eq_of_continuationMatrix_ne_zero {x y}
    (h : ω.continuationMatrix J Ks Kt hHm hHp B x y ≠ 0) :
    floerDegree hHm x = floerDegree hHp y := by
  rw [floerDegree_def, floerDegree_def, orbitConleyZehnderIndex_eq_of_continuationMatrix_ne_zero h]

/-- Between nondegenerate orbits of the same degree `TauCeti.SymplecticForm.floerDegree`, the
continuation matrix counts the Floer cylinders modulo two. This is
`TauCeti.SymplecticForm.continuationMatrix_apply_of_eq`, with the Conley–Zehnder indices replaced by
the degrees. -/
theorem continuationMatrix_apply_of_floerDegree_eq {Lm Lp : ℝ≥0}
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn Hp B}
    (hx : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x.val 0))
    (hy : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y.val 0))
    (h : floerDegree hHm x = floerDegree hHp y) :
    ω.continuationMatrix J Ks Kt hHm hHp B x y =
      Nat.card (ω.connectingCylinderSet J Ks Kt B x y) :=
  continuationMatrix_apply_of_eq ((floerDegree_eq_floerDegree_iff hHm hHp hLm hLp hx hy).1 h)

/-- If an entry of the continuation matrix is not zero, there is a Floer cylinder between the two
orbits. -/
theorem nonempty_connectingCylinderSet_of_continuationMatrix_ne_zero {x y}
    (h : ω.continuationMatrix J Ks Kt hHm hHp B x y ≠ 0) :
    (ω.connectingCylinderSet J Ks Kt B x y).Nonempty := by
  rw [continuationMatrix_apply_of_eq (orbitConleyZehnderIndex_eq_of_continuationMatrix_ne_zero h)]
    at h
  by_contra hne
  exact h (by simp [not_nonempty_iff_eq_empty.1 hne])

/-- The entries of the continuation matrix depend only on the Hamiltonian vector fields, the almost
complex structures and the loops of the two orbits. In particular they do not change when functions
on the domain are added to the components of the perturbation, and functions of time to the
Hamiltonians of the ends. -/
theorem continuationMatrix_apply_eq_of_hamiltonianVectorField_eq
    {Ks' Kt' : ℝ × ℝ → V → ℝ} {Hm' Hp' : ℝ → V → ℝ}
    (hHm' : ContDiff ℝ 2 (uncurry Hm')) (hHp' : ContDiff ℝ 2 (uncurry Hp'))
    (hs : ∀ z, ω.hamiltonianVectorField (Ks z) = ω.hamiltonianVectorField (Ks' z))
    (ht : ∀ z, ω.hamiltonianVectorField (Kt z) = ω.hamiltonianVectorField (Kt' z))
    (hm : ∀ t, ω.hamiltonianVectorField (Hm t) = ω.hamiltonianVectorField (Hm' t))
    (hp : ∀ t, ω.hamiltonianVectorField (Hp t) = ω.hamiltonianVectorField (Hp' t))
    {x : ω.periodicOrbitsIn Hm B} {x' : ω.periodicOrbitsIn Hm' B}
    {y : ω.periodicOrbitsIn Hp B} {y' : ω.periodicOrbitsIn Hp' B}
    (hx : x.val = x'.val) (hy : y.val = y'.val) :
    ω.continuationMatrix J Ks Kt hHm hHp B x y =
      ω.continuationMatrix J Ks' Kt' hHm' hHp' B x' y' := by
  have hix := ω.orbitConleyZehnderIndex_congr hHm
    (periodicOrbitsIn.continuous x) hHm' (periodicOrbitsIn.continuous x') hm hx
  have hiy := ω.orbitConleyZehnderIndex_congr hHp
    (periodicOrbitsIn.continuous y) hHp' (periodicOrbitsIn.continuous y') hp hy
  by_cases h : ω.orbitConleyZehnderIndex hHm' (periodicOrbitsIn.continuous x') =
      ω.orbitConleyZehnderIndex hHp' (periodicOrbitsIn.continuous y')
  · rw [continuationMatrix_apply_of_eq h, continuationMatrix_apply_of_eq (by rwa [hix, hiy]),
      connectingCylinderSet_eq_of_hamiltonianVectorField_eq hs ht, hx, hy]
  · rw [continuationMatrix_apply_of_ne h, continuationMatrix_apply_of_ne (by rwa [hix, hiy])]

/-- **The continuation map of data that do not depend on `s` keeps every loop.** A nonzero entry of
the continuation matrix of the data `(J_t, 0, H_t)` joins two orbits with the same loop. No
regularity of the data is needed: between different loops the translations in `s` act freely on the
cylinders, so there are none or infinitely many, and `Nat.card` is zero in both cases. -/
theorem coe_eq_coe_of_continuationMatrix_comp_snd_ne_zero {J : ℝ → V → AlmostComplexStructure V}
    {H : ℝ → V → ℝ} {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn Hp B}
    (h : ω.continuationMatrix (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) hHm hHp B x y ≠ 0) :
    (x : ℝ → V) = y := by
  by_contra hne
  obtain ⟨u, hu⟩ := nonempty_connectingCylinderSet_of_continuationMatrix_ne_zero h
  rw [mem_connectingCylinderSet_comp_snd_iff] at hu
  have hinj : Injective fun a : ℝ ↦ (⟨fun z ↦ u (z + (a, 0)),
      mem_connectingCylinderSet_comp_snd_iff.2 (hu.comp_add_right a)⟩ :
        ω.connectingCylinderSet (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) B x y) := by
    intro a b hab
    refine (sub_eq_zero.1 (hu.eq_zero_of_comp_add_eq hne fun z ↦ ?_)).symm
    have hz : u (z + (-a, 0) + (a, 0)) = u (z + (-a, 0) + (b, 0)) :=
      congrFun (congrArg Subtype.val hab) (z + (-a, 0))
    rwa [show z + (-a, 0) + (a, 0) = z by ext <;> simp,
      show z + (-a, 0) + (b, 0) = z + (b - a, 0) by ext <;> simp [sub_eq_neg_add, add_assoc]] at hz
  have := Infinite.of_injective _ hinj
  rw [continuationMatrix_apply_of_eq (orbitConleyZehnderIndex_eq_of_continuationMatrix_ne_zero h),
    Nat.card_eq_zero_of_infinite, Nat.cast_zero] at h
  exact h rfl

end Defs

section Action

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ}
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)} {B : Set V}

section Homotopy

variable {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → V}
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) {b : ℝ × ℝ → ℝ}
  (hb : IntegrableOn b ((univ : Set ℝ) ×ˢ Icc 0 1))
  (hHb : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ B,
    -fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal ≤ b z)
include hcyl hH hJ hHper hB hJt hb hHb

/-- **The action shift of the continuation map.** Let `H_{(s, t)}` be a smooth homotopy of period
one in `t`, equal to `H₋` for `s ≤ -R` and to `H₊` for `s ≥ R`, let `J` be smooth, cylindrical near
the ends and tamed by `ω` on the compact set `B`, and let `b` be integrable on `ℝ × [0, 1]` with
`-∂_s H_{(s, t)}(x) ≤ b(s, t)` for `x ∈ B`. If the entry of the continuation matrix at `(x, y)` is
not zero, then `A(x) ≤ A(y) + ∫ b`. -/
theorem hamiltonianAction_le_add_integral_of_continuationMatrix_ne_zero {x y}
    (h : ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B x y ≠ 0) :
    ω.hamiltonianAction Hm x ≤
      ω.hamiltonianAction Hp y + ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, b z := by
  obtain ⟨u, hu⟩ := nonempty_connectingCylinderSet_of_continuationMatrix_ne_zero h
  exact hamiltonianAction_le_add_integral_of_mem_connectingCylinderSet hcyl hH hJ hHper hB hJt
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.hasDerivAt y) hb hHb hu

omit hb hHb in
/-- **Monotone homotopies do not lower the action.** Under the hypotheses of
`TauCeti.SymplecticForm.hamiltonianAction_le_add_integral_of_continuationMatrix_ne_zero` on the
data, suppose that the homotopy is monotone on `B`: `0 ≤ ∂_s H_{(s, t)}(x)` for `x ∈ B`. If the
entry of the continuation matrix at `(x, y)` is not zero, then `A(x) ≤ A(y)`. -/
theorem hamiltonianAction_le_of_continuationMatrix_ne_zero_of_monotone
    (hmono : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ B,
      0 ≤ fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal) {x y}
    (h : ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B x y ≠ 0) :
    ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y := by
  simpa using hamiltonianAction_le_add_integral_of_continuationMatrix_ne_zero hcyl hH hJ hHper hB
    hJt (b := 0) integrableOn_zero (fun z hz x hx ↦ neg_nonpos.2 (hmono z hz x hx)) h

/-- **The continuation map shifts the action filtration by at most `∫ b`.** Under the hypotheses of
`TauCeti.SymplecticForm.hamiltonianAction_le_add_integral_of_continuationMatrix_ne_zero`, if the
coefficients `f` are supported on the orbits of `H₋` of action at least `a`, then their image under
the continuation map is supported on the orbits of `H₊` of action at least `a - ∫ b`. -/
theorem sub_integral_le_hamiltonianAction_of_vecMul_continuationMatrix_ne_zero
    [Fintype (ω.periodicOrbitsIn Hm B)] {f : ω.periodicOrbitsIn Hm B → ZMod 2} {a : ℝ}
    (hf : ∀ x, f x ≠ 0 → a ≤ ω.hamiltonianAction Hm x) {y}
    (hy : (f ᵥ* ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B) y ≠ 0) :
    a - ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, b z ≤ ω.hamiltonianAction Hp y := by
  rw [Matrix.vecMul, dotProduct] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hle := hamiltonianAction_le_add_integral_of_continuationMatrix_ne_zero hcyl hH hJ hHper hB
    hJt hb hHb (right_ne_zero_of_mul hx)
  linarith [hf x (left_ne_zero_of_mul hx)]

end Homotopy

section Reparam

variable {J : ℝ × ℝ → V → AlmostComplexStructure V} {K : ℝ × ℝ → V → ℝ} {β : ℝ → ℝ} {R : ℝ}
  {u₀ : ℝ × ℝ → V}
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) (fun z ↦ K (β z.1, z.2)) Jm Jp Hm Hp R u₀)
  (hK : ContDiff ℝ (⊤ : ℕ∞) (uncurry K)) (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hβm : Monotone β)
  (hβ₀ : ∀ s ≤ -R, β s = 0) (hβ₁ : ∀ s, R ≤ s → β s = 1)
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hKper : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t, K (θ, t + 1) = K (θ, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
include hcyl hK hβ hβm hβ₀ hβ₁ hJ hKper hB hJt

/-- **The action shift of the continuation map of a reparametrized path.** Let `K_ϑ`,
`ϑ ∈ [0, 1]`, be a smooth path of Hamiltonians of period one in `t` from `H₋` to `H₊`, let `β` be a
nondecreasing smooth function equal to `0` for `s ≤ -R` and to `1` for `s ≥ R`, and let `J` be
smooth, cylindrical near the ends and tamed by `ω` on the compact set `B`. Suppose that
`-∂_ϑ K_ϑ(t, x) ≤ k(t)` for `x ∈ B`, where `k` is integrable on `[0, 1]`. If the entry at `(x, y)`
of the continuation matrix of the homotopy `H_{(s, t)} = K_{β(s)}(t, ·)` is not zero, then
`A(x) ≤ A(y) + ∫₀¹ k`. The bound does not depend on `β`. -/
theorem hamiltonianAction_le_add_integral_of_continuationMatrix_reparam_ne_zero {k : ℝ → ℝ}
    (hki : IntegrableOn k (Icc 0 1))
    (hk : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, -deriv (fun θ ↦ K (θ, t) x) θ ≤ k t)
    {x y} (h : ω.continuationMatrix J (fun _ _ ↦ 0) (fun z ↦ K (β z.1, z.2)) hHm hHp B x y ≠ 0) :
    ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + ∫ t in Icc 0 1, k t := by
  -- Bound `-∂_s H = -β'(s) ∂_ϑ K` by `b(s, t) = β'(s) k(t)`. As `∫ β' = 1`, its integral is
  -- `∫₀¹ k`.
  have hβi : Integrable (deriv β) :=
    integrable_deriv_of_forall_le_of_forall_ge (hβ.of_le (by simp)) hβ₀ hβ₁
  have hβ1 : ∫ s, deriv β s = 1 := by
    rw [integral_deriv_eq_sub_of_forall_le_of_forall_ge (hβ.of_le (by simp)) hβ₀ hβ₁, sub_zero]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hint : ∫ z in (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, deriv β z.1 * k z.2 =
      ∫ t in Icc 0 1, k t := by
    rw [hvol, setIntegral_prod_mul, setIntegral_univ, hβ1, one_mul]
  have hrange (s : ℝ) : β s ∈ Icc (0 : ℝ) 1 :=
    ⟨(hβ₀ _ (min_le_right s (-R))).symm.trans_le (hβm (min_le_left _ _)),
      (hβm (le_max_left s R)).trans_eq (hβ₁ _ (le_max_right _ _))⟩
  rw [← hint]
  refine hamiltonianAction_le_add_integral_of_continuationMatrix_ne_zero hcyl
    (hK.comp (((hβ.comp (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)) hJ
    (fun s t ↦ hKper (β s) (hrange s) t) hB hJt ?_ (fun z hz x hx ↦ ?_) h
  · rw [IntegrableOn, hvol, ← Measure.prod_restrict]
    exact hβi.integrableOn.mul_prod hki
  · -- The chain rule: `∂_s H = β'(s) ∂_ϑ K(β(s), t)`.
    have hKx : ContDiff ℝ (⊤ : ℕ∞) fun w ↦ K w x := hK.comp (contDiff_id.prodMk contDiff_const)
    rw [stdComplexLineReal_eq, fderiv_comp_prodMap_apply_mk_one_zero (f := fun w ↦ K w x)
      (hβ.differentiable (by simp) _) (hKx.differentiable (by simp) _), smul_eq_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (hk _ (hrange _) _ hz.2 x hx) hβm.deriv_nonneg

/-- **The action shift of a path close to the linear one.** Under the hypotheses of
`TauCeti.SymplecticForm.hamiltonianAction_le_add_integral_of_continuationMatrix_reparam_ne_zero`,
suppose instead that `∂_ϑ K_ϑ ≥ H₊ - H₋ - ε` and `H₋ - H₊ ≤ h(t)` on `B`, where `h` is integrable on
`[0, 1]`. If the entry of the continuation matrix at `(x, y)` is not zero, then
`A(x) ≤ A(y) + ∫₀¹ h + ε`. -/
theorem hamiltonianAction_le_add_integral_add_of_continuationMatrix_reparam_ne_zero {ε : ℝ}
    (hε : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B,
      Hp t x - Hm t x - ε ≤ deriv (fun θ ↦ K (θ, t) x) θ)
    {h : ℝ → ℝ} (hhi : IntegrableOn h (Icc 0 1))
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, Hm t x - Hp t x ≤ h t) {x y}
    (hne : ω.continuationMatrix J (fun _ _ ↦ 0) (fun z ↦ K (β z.1, z.2)) hHm hHp B x y ≠ 0) :
    ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + ((∫ t in Icc 0 1, h t) + ε) := by
  have hint : ∫ t in Icc (0 : ℝ) 1, (h t + ε) = (∫ t in Icc 0 1, h t) + ε := by
    rw [integral_add hhi (integrable_const ε)]
    simp
  rw [← hint]
  exact hamiltonianAction_le_add_integral_of_continuationMatrix_reparam_ne_zero hcyl hK hβ hβm hβ₀
    hβ₁ hJ hKper hB hJt (k := fun t ↦ h t + ε) (hhi.add (integrable_const ε))
    (fun θ hθ t ht x hx ↦ by linarith [hε θ hθ t ht x hx, hh t ht x hx]) hne

end Reparam

/-- **The action shift of the continuation map of the linear homotopy.** Let `H₋` and `H₊` be smooth
Hamiltonians of period one in time with `H₋_t - H₊_t ≤ h(t)` on the compact set `B` for
`t ∈ [0, 1]`, where `h` is integrable on `[0, 1]`, and let `J₋` and `J₊` be smooth families of
almost complex structures tamed by `ω`. If the entry at `(x, y)` of the continuation matrix of the
homotopies from `(J₋, H₋)` to `(J₊, H₊)` is not zero, for solutions with values in `B`, then
`A(x) ≤ A(y) + ∫₀¹ h`. -/
theorem hamiltonianAction_le_add_integral_of_continuationMatrix_continuationHomotopy_ne_zero
    {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀)
    {hJmt : ∀ t x, ω.Tames (Jm t x)} {hJpt : ∀ t x, ω.Tames (Jp t x)}
    (hJm : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJp : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hHms : ContDiff ℝ (⊤ : ℕ∞) (uncurry Hm)) (hHps : ContDiff ℝ (⊤ : ℕ∞) (uncurry Hp))
    (hHmper : Periodic Hm 1) (hHpper : Periodic Hp 1) (hB : IsCompact B) {h : ℝ → ℝ}
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ B, Hm t x - Hp t x ≤ h t)
    (hhi : IntegrableOn h (Icc 0 1)) {x y}
    (hne : ω.continuationMatrix (continuationAlmostComplex h₀ Jm Jp hJmt hJpt) (fun _ _ ↦ 0)
      (continuationHomotopy Hm Hp) hHm hHp B x y ≠ 0) :
    ω.hamiltonianAction Hm x ≤ ω.hamiltonianAction Hp y + ∫ t in Icc 0 1, h t := by
  -- The linear homotopy is the reparametrization by `β` of the path `ϑ ↦ H₋ + ϑ (H₊ - H₋)`, whose
  -- derivative is `H₊ - H₋`.
  have hK : (fun z : ℝ × ℝ ↦ linearHomotopy id Hm Hp (smoothTransition z.1, z.2)) =
      continuationHomotopy Hm Hp := by
    funext z x
    simp [linearHomotopy_def, continuationHomotopy_def]
  have hcyl := isCylindricalNearEnds_continuationHomotopy h₀ (hJmt := hJmt) (hJpt := hJpt)
    (hJm.of_le (by simp)) (hJp.of_le (by simp)) hHm hHp 0
  rw [← hK] at hne hcyl
  refine hamiltonianAction_le_add_integral_of_continuationMatrix_reparam_ne_zero hcyl
    (contDiff_uncurry_linearHomotopy contDiff_id hHms hHps) smoothTransition.contDiff
    smoothTransition.monotone (fun s hs ↦ smoothTransition.zero_of_nonpos (by linarith))
    (fun s hs ↦ smoothTransition.one_of_one_le hs) (contDiff_continuationAlmostComplex h₀ hJm hJp)
    (fun θ _ t ↦ funext fun x ↦ by simp [linearHomotopy_def, hHmper t, hHpper t]) hB
    (fun z x _ ↦ tames_continuationAlmostComplex h₀ z x) hhi (fun θ _ t ht x hx ↦ ?_) hne
  simpa [linearHomotopy_def] using hh t ht x hx

end Action

section Regular

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B : Set F}

attribute [local instance] InnerProductSpace.complexToReal

/-- **The cylinders counted by the continuation matrix are finite in number.** Let
`ω = Im ⟪·, ·⟫`. Let `H_{(s, t)}` be a smooth homotopy of period one in `t`, equal to `H₋` for
`s ≤ -R` and to `H₊` for `s ≥ R`, and let `J` be smooth, of period one in `t`, cylindrical near the
ends and compatible with `ω`. Let the suspended vector fields of `H₋` and `H₊` be globally
Lipschitz, and let the one-periodic orbits of `H₋` and `H₊` in the compact set `B` be nondegenerate.

Suppose that the data are regular: the linearized operator on `W^{1,2}` of every finite-energy Floer
cylinder in `B` is surjective (`hreg`), and so is that of every nonstationary connecting trajectory
in `B` for `(H₋, J₋)` (`hregm`) and for `(H₊, J₊)` (`hregp`). Then between orbits `x₋` of `H₋` and
`x₊` of `H₊` with the same Conley–Zehnder index there are only finitely many Floer cylinders in
`B`. -/
theorem finite_connectingCylinderSet_of_orbitConleyZehnderIndex_eq
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {H : ℝ × ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → F}
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hHper : ∀ s t, H (s, t + 1) = H (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp))
    (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x)) {Lm Lp : ℝ≥0}
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hreg : ∀ E, ∀ u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E,
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H u))
    (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
    (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
    {xm xp : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hindex : ω.orbitConleyZehnderIndex hHm
        (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) =
      ω.orbitConleyZehnderIndex hHp
        (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt)) :
    (ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp).Finite := by
  -- All these cylinders have energy below one bound `E`.
  obtain ⟨E, hE⟩ := exists_connectingCylinderSet_subset_floerCylinderSet hcyl hH hJ hHper hB
    (fun z x _ ↦ (hJc z x).tames) hxm hxp
  exact (finite_setOf_mem_floerCylinderSet_and_tendsto_of_orbitConleyZehnderIndex_eq hω hcyl
    contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hJper hHm hHp hB hJc hLm hLp hndm hndp (hreg E)
    hregm hregp hxm hxp hindex).subset fun u hu ↦ by
      obtain ⟨-, hum, hup⟩ := mem_connectingCylinderSet.1 hu
      exact ⟨hE hu, hum.tendsto_at 0, hup.tendsto_at 0⟩

/-- **Finiteness of the cylinders between orbits of the same degree.** Under the hypotheses of
`TauCeti.SymplecticForm.finite_connectingCylinderSet_of_orbitConleyZehnderIndex_eq`, if the orbits
`x₋` of `H₋` and `x₊` of `H₊` in `B` have the same degree `TauCeti.SymplecticForm.floerDegree`,
there are only finitely many Floer cylinders in `B` from `x₋` to `x₊`. -/
theorem finite_connectingCylinderSet_of_floerDegree_eq
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {H : ℝ × ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → F}
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hHper : ∀ s t, H (s, t + 1) = H (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp))
    (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x)) {Lm Lp : ℝ≥0}
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hreg : ∀ E, ∀ u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E,
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H u))
    (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
    (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
    {xm : ω.periodicOrbitsIn Hm B} {xp : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHm xm = floerDegree hHp xp) :
    (ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp).Finite :=
  finite_connectingCylinderSet_of_orbitConleyZehnderIndex_eq hω hcyl hH hJ hHper hJper hHm hHp hB
    hJc hLm hLp hndm hndp hreg hregm hregp (periodicOrbitsIn.hasDerivAt xm)
    (periodicOrbitsIn.hasDerivAt xp) ((floerDegree_eq_floerDegree_iff hHm hHp hLm hLp
      (hndm _ (periodicOrbitsIn.periodic xm) (periodicOrbitsIn.hasDerivAt xm)
        (periodicOrbitsIn.apply_mem xm))
      (hndp _ (periodicOrbitsIn.periodic xp) (periodicOrbitsIn.hasDerivAt xp)
        (periodicOrbitsIn.apply_mem xp))).1 h)

/-- **Regular continuation cylinders do not lower the degree.** Let `ω = Im ⟪·, ·⟫`. Let the Floer
data `(J, K_s, K_t)` be smooth and cylindrical near the ends, with `K_s` and `K_t` of period one in
`t` and `J` compatible with `ω`, let the suspended vector fields of `H₋` and `H₊` be globally
Lipschitz, and suppose that the linearized operator on `W^{1,2}` of every finite-energy Floer
cylinder in the compact set `B` is surjective. If there is a Floer cylinder in `B` from the
nondegenerate orbit `x` of `H₋` to the nondegenerate orbit `y` of `H₊`, then the degree of `x` is at
most that of `y`. -/
theorem floerDegree_le_of_nonempty_connectingCylinderSet
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → F}
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x))
    {Lm Lp : ℝ≥0} (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hreg : ∀ E, ∀ u ∈ ω.floerCylinderSet J Ks Kt B E,
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}
    {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn Hp B}
    (hx : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x.val 0))
    (hy : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y.val 0))
    (h : (ω.connectingCylinderSet J Ks Kt B x y).Nonempty) :
    floerDegree hHm x ≤ floerDegree hHp y := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨E, hu⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  rw [floerDegree_def, floerDegree_def]
  exact Int.floor_mono (orbitConleyZehnderIndex_le_of_mem_floerCylinderSet hω hcyl hKs hKt hJ
    hKsper hKtper hHm hHp hB hJc hLm hLp (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.hasDerivAt y) hx hy hu hum hup (hreg E u hu))

/-- **The linearized operator of a regular continuation cylinder on `W^{1,q}`.** Let
`ω = Im ⟪·, ·⟫`. Let the Floer data `(J, K_s, K_t)` be smooth and cylindrical near the ends, of
period one in `t`, with `J` compatible with `ω`, and let the suspended vector fields of `H₋` and
`H₊` be globally Lipschitz. Let `u` be a Floer cylinder in the compact set `B` from the
nondegenerate orbit `x` of `H₋` to the nondegenerate orbit `y` of `H₊` whose linearized operator on
`W^{1,2}` is onto. Then for every `2 ≤ q < ∞` its linearized operator on `W^{1,q}` is Fredholm and
onto, and its index is `deg y - deg x`. -/
theorem isFredholm_floerSobolevOperator_and_surjective_and_index_eq_of_mem_connectingCylinderSet
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → F}
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x))
    {Lm Lp : ℝ≥0} (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}
    {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn Hp B}
    (hx : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (x.val 0))
    (hy : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y.val 0))
    {u : ℝ × ℝ → F} (hu : u ∈ ω.connectingCylinderSet J Ks Kt B x y)
    (hs : Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    {q : ENNReal} [Fact (1 ≤ q)] (hq : 2 ≤ q) (hqt : q ≠ ⊤) :
    (ω.floerSobolevOperator q (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).IsFredholm ∧
      Surjective (ω.floerSobolevOperator q
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∧
      (ω.floerSobolevOperator q (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index = floerDegree hHp y - floerDegree hHm x := by
  obtain ⟨⟨E, hE⟩, hm, hp⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨hF, hi, hiff⟩ :=
    isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_and_surjective_iff_of_two_le hω hcyl hKs
      hKt hJ hKsper hKtper hJper hHm hHp hB hJc hLm hLp (periodicOrbitsIn.hasDerivAt x)
      (periodicOrbitsIn.hasDerivAt y) hx hy hE hm hp hq hqt
  refine ⟨hF, hiff.1 hs, ?_⟩
  rw [← intCast_floerDegree hHp hLp y hy, ← intCast_floerDegree hHm hLm x hx] at hi
  exact_mod_cast hi

section Constant

variable {J : ℝ → F → AlmostComplexStructure F} {H : ℝ → F → ℝ}
  [DecidableEq (ω.periodicOrbitsIn H B)]
  (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hHper : Periodic H 1)
  (hJ : ContDiff ℝ 2 fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x)) {L : ℝ≥0}
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
include hω hH hHper hJ hJper hJc hL hnd hreg

/-- **The continuation map of a constant homotopy is the identity.** Let `ω = Im ⟪·, ·⟫`. Let `H`
be smooth and `J` jointly `C²`, both of period one in time, with `J` compatible with `ω` and the
suspended vector field of `H` globally Lipschitz, and let the one-periodic orbits of `H` in the set
`B` be nondegenerate. Suppose that the linearized operator on `W^{1,2}` of every nonstationary
connecting trajectory in `B` is surjective. Then the continuation matrix of the data
`(J_t, 0, H_t)`, which do not depend on `s`, is the identity matrix. -/
theorem continuationMatrix_comp_snd_eq_one {hH₀ hH₁ : ContDiff ℝ 2 (uncurry H)} :
    ω.continuationMatrix (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) hH₀ hH₁ B = 1 := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hndw (w : ω.periodicOrbitsIn H B) := hnd _ (periodicOrbitsIn.periodic w)
    (periodicOrbitsIn.hasDerivAt w) (periodicOrbitsIn.apply_mem w)
  -- A trajectory between orbits of the same index is stationary, since others raise the index.
  have hstat {x y : ω.periodicOrbitsIn H B}
      (hxy : ω.orbitConleyZehnderIndex hH₀ (periodicOrbitsIn.continuous x) =
        ω.orbitConleyZehnderIndex hH₁ (periodicOrbitsIn.continuous y)) {u : ℝ × ℝ → F}
      (hu : ω.IsConnectingTrajectory H J B x y u) (s t : ℝ) : u (s, t) = u (0, t) := by
    by_contra hne
    exact (lt_add_one _).not_ge ((hu.orbitConleyZehnderIndex_add_one_le ⟨s, t, hne⟩ hω
      (hH.of_le (hle (n := 3))) hHper hJ hJper hJc hL
      (periodicOrbitsIn.hasDerivAt x) (hndw x) (periodicOrbitsIn.hasDerivAt y) (hndw y)
      (hreg _ _ u hu ⟨s, t, hne⟩)).trans_eq hxy.symm)
  ext x y
  by_cases hxy : x = y
  · -- From an orbit to itself there is only the stationary cylinder.
    subst hxy
    have hset : ω.connectingCylinderSet (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) B x x =
        {fun z ↦ (x : ℝ → F) z.2} := by
      refine eq_singleton_iff_unique_mem.2 ⟨mem_connectingCylinderSet_comp_snd_iff.2
        (isConnectingTrajectory_comp_snd hH J (periodicOrbitsIn.periodic x)
          (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.apply_mem x)),
        fun u hu ↦ ?_⟩
      rw [mem_connectingCylinderSet_comp_snd_iff] at hu
      refine funext fun ⟨s, t⟩ ↦ (hstat rfl hu s t).trans (tendsto_nhds_unique ?_
        (hu.tendstoUniformly_atTop.tendsto_at t))
      exact tendsto_const_nhds.congr fun s ↦ (hstat rfl hu s t).symm
    rw [Matrix.one_apply_eq, continuationMatrix_apply_of_eq rfl, hset]
    simp
  · -- A nonzero entry keeps the loop.
    rw [Matrix.one_apply_ne hxy]
    by_contra hne
    exact hxy (Subtype.ext (coe_eq_coe_of_continuationMatrix_comp_snd_ne_zero hne))

/-- **The continuation map of the homotopy from `(J, H)` to itself is the identity.** Under the
hypotheses of `TauCeti.SymplecticForm.continuationMatrix_comp_snd_eq_one`, the matrix of the
continuation homotopies of almost complex structures and of Hamiltonians from `(J, H)` to `(J, H)`
is the identity matrix. -/
theorem continuationMatrix_continuationHomotopy_self {J₀ : AlmostComplexStructure F}
    (h₀ : ω.Compatible J₀) {hJ₀ hJ₁ : ∀ t x, ω.Tames (J t x)}
    {hH₀ hH₁ : ContDiff ℝ 2 (uncurry H)} :
    ω.continuationMatrix (continuationAlmostComplex h₀ J J hJ₀ hJ₁) (fun _ _ ↦ 0)
      (continuationHomotopy H H) hH₀ hH₁ B = 1 := by
  rw [continuationHomotopy_self, show continuationAlmostComplex h₀ J J hJ₀ hJ₁ = fun z ↦ J z.2 from
    funext fun z ↦ funext (continuationAlmostComplex_self h₀ z)]
  exact continuationMatrix_comp_snd_eq_one hω hH hHper hJ hJper hJc hL hnd hreg

end Constant

end Regular

end TauCeti.SymplecticForm
