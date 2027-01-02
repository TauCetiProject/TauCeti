/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.JetSymbol.Vacuum
public import TauCeti.Algebra.Lie.Current.Vacuum.Mode.Center
public import TauCeti.RingTheory.Derivation.ModeAlgebra.DifferentialPolynomial

/-!
# The center of the completed enveloping algebra as a completed mode algebra

Let `V` be the vacuum module and `Û` the completed enveloping algebra of the residue central
extension of `L((t))` for an invariant symmetric form on a Lie algebra `L` over a field `K`, at a
central value `a`. Let `Z` be the center of `Û`, and let `𝔷` be the center of the affine vertex
algebra `V`, a commutative differential algebra. Throughout, `V` is assumed to be additively
torsion-free, which holds in characteristic zero. The modes `v₍ₙ₎` of the states `v ∈ 𝔷` lie in `Z`
(`TauCeti.CurrentAlgebra.centerModeFamily`).

Let `zᵢ`, for `i` in a finite type `ι`, be central states whose modes have prescribed jet symbols
`Pᵢ` (`TauCeti.CurrentAlgebra.HasJetSymbols`). Then there is a continuous homomorphism from the
functions on tuples `(qᵢ)` of Laurent series to `Z`, which sends the coefficient of `tʲ` in `qᵢ` to
`(zᵢ)₍₋ⱼ₋₁₎`. This file shows that it sends the mode `q ↦ Res tⁿ Q(q) dt` of a differential
polynomial `Q` to the mode of index `n` of the central state `Q(z)`
(`TauCeti.CurrentAlgebra.HasJetSymbols.centerHom_mode`).

Suppose that the jet coordinates of the symbols `Pᵢ` are algebraically independent, and that the
homomorphism is surjective. Then it is an isomorphism, the `zᵢ` are free generators of the
differential algebra `𝔷` (`TauCeti.CurrentAlgebra.HasJetSymbols.lift_bijective`), and `Z` is the
completed mode algebra of `𝔷` (`TauCeti.CurrentAlgebra.HasJetSymbols.modeAlgebraEquiv`): every
relation between the modes of central states follows from the rules for the modes of `1`, of a
translate and of a product. For a discrete commutative `K`-algebra `R`, the continuous characters
`χ : Z → R` are then the homomorphisms of differential algebras `𝔷 → R((t))`, by
`v ↦ ∑ₙ χ(v₍ₙ₎) t^(-n-1)` (`TauCeti.CurrentAlgebra.HasJetSymbols.laurentEquiv_map_bijective`).

If `L` is split semisimple and the `Pᵢ` are polynomial generators of `S(L)^L`, then these
assumptions hold, by `LieSubalgebra.algebraicIndependent_jetCoord` and
`TauCeti.CurrentAlgebra.HasJetSymbols.centerHom_bijective_of_lieInvariants`. The existence of
central states with these symbols, at the critical level, is not proved here. For `sl n` they are
the higher Segal--Sugawara states, see `TauCeti.CurrentAlgebra.slCriticalModeAlgebraEquiv`.

## Main definitions

* `TauCeti.CurrentAlgebra.HasJetSymbols.modeAlgebraEquiv`: the isomorphism of topological algebras
  from the completed mode algebra of `𝔷` to `Z`.

## Main results

* `TauCeti.CurrentAlgebra.hasJetSymbols_centerModeFamily`: the modes of homogeneous central states
  as series with jet symbols.
* `TauCeti.CurrentAlgebra.HasJetSymbols.centerHom_mode`: the modes of differential polynomials in
  the central states `zᵢ`.
* `TauCeti.CurrentAlgebra.HasJetSymbols.lift_bijective`: the `zᵢ` are free generators of `𝔷`, if
  the jet coordinates of the `Pᵢ` are algebraically independent and the modes of the `zᵢ` generate
  `Z` topologically.
* `TauCeti.CurrentAlgebra.HasJetSymbols.centralCharacter_mode_lift`,
  `TauCeti.CurrentAlgebra.HasJetSymbols.centralCharacter_mode`: the values of the central characters
  at the modes of central states.
* `TauCeti.CurrentAlgebra.HasJetSymbols.laurentEquiv_map_bijective`: the continuous characters of
  `Z` as homomorphisms of differential algebras from `𝔷` to Laurent series.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.2 for
  the completed enveloping algebra of a vertex algebra, and §4.3.2, Proposition 4.3.4 and
  Lemma 4.3.5, for the center of the completed enveloping algebra as the algebra of modes of the
  center of the vertex algebra.
-/

public section

noncomputable section

open Derivation
open scoped LaurentSeries

-- The coefficientwise algebra structure on Laurent series, as in
-- `Derivation.ModeFamily.laurentEquiv`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

open HasseSchmidtAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
  [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

local notation "Z" => Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)
local notation "𝔷" => FormalVertexAxioms.center (vacuumFormalVertexAxioms Φ hΦ hΦs a)
local notation "T" =>
  FormalVertexAxioms.centerDerivation (vacuumFormalVertexAxioms Φ hΦ hΦs a)

variable {ι : Type*} {P : ι → SymmetricAlgebra K L} {d : ι → ℕ}
  {z : ι → (vacuumFormalVertexAxioms Φ hΦ hΦs a).center}

/-- **The modes of central states as series with jet symbols.** If `zᵢ` is a central state of
conformal weight `dᵢ` whose symbol in degree `dᵢ` is the function `Pᵢ(A(0))` on the arcs
`A(u) ∈ L*⟦u⟧`, then the series `∑ⱼ (zᵢ)₍₋ⱼ₋₁₎ tʲ` have the jet symbols `Pᵢ` in degrees `dᵢ`. -/
theorem hasJetSymbols_centerModeFamily
    (hd : ∀ i, (z i : VacuumModule Φ hΦ hΦs a) ∈ vacuumDegreePiece Φ hΦ hΦs a (d i))
    (hP : ∀ i, HasVacuumSymbol Φ hΦ hΦs a (d i) (z i) (jetCoord K ⊤ (P i) 0)) :
    HasJetSymbols P d fun i j ↦ (centerModeFamily Φ hΦ hΦs a).mode (-j - 1) (z i) := by
  convert hasJetSymbols_vacuumMode (fun i ↦
    mem_center_vacuumFormalVertexAxioms_iff_forall_vacuumMode_mem_center.1 (z i).property) hd hP
  exact coe_centerModeFamily_mode ..

namespace HasJetSymbols

variable [Finite ι]
  (h : HasJetSymbols P d fun i j ↦ (centerModeFamily Φ hΦ hΦs a).mode (-j - 1) (z i))

/-- **The modes of a differential polynomial in central states.** The homomorphism from the
functions on tuples of Laurent series to the center of `Û` sends the mode `q ↦ Res tⁿ Q(q) dt` of a
differential polynomial `Q` to the mode `Q(z)₍ₙ₎` of the central state `Q(z)`. -/
@[simp]
theorem centerHom_mode (n : ℤ) (Q : DifferentialPolynomial K ι) :
    h.centerHom (DifferentialPolynomial.mode n Q) =
      (centerModeFamily Φ hΦ hΦs a).mode n (DifferentialPolynomial.lift T z Q) :=
  DifferentialPolynomial.map_mode_eq_mode_lift (centerModeFamily Φ hΦ hΦs a)
    ⟨h.centerHom, h.continuous_centerHom⟩
    (fun i j ↦ (h.centerHom_coord i j).trans (by rw [neg_sub_comm])) n Q

section Equiv

variable (hP : AlgebraicIndependent K fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2)
  (hs : Function.Surjective h.centerHom)

/-- The isomorphism from the center to the functions on tuples of Laurent series sends the mode
`Q(z)₍ₙ₎` to the function `q ↦ Res tⁿ Q(q) dt`. -/
@[simp]
theorem centerEquiv_symm_mode_lift (n : ℤ) (Q : DifferentialPolynomial K ι) :
    (h.centerEquiv hP hs).symm
        ((centerModeFamily Φ hΦ hΦs a).mode n (DifferentialPolynomial.lift T z Q)) =
      DifferentialPolynomial.mode n Q := by
  rw [← h.centerHom_mode, centerEquiv_symm_centerHom]

/-- The isomorphism from the center to the functions on tuples of Laurent series sends the mode
`(zᵢ)₍ₙ₎` to the coordinate `q_(i,-n-1)`. -/
@[simp]
theorem centerEquiv_symm_mode_generator (n : ℤ) (i : ι) :
    (h.centerEquiv hP hs).symm ((centerModeFamily Φ hΦ hΦs a).mode n (z i)) =
      LaurentCoordinateAlgebra.coord i (-1 - n) := by
  simpa using h.centerEquiv_symm_mode_lift hP hs n (MvPolynomial.X (i, 0))

/-- **The values of `χ_q` at the modes of differential polynomials in the `zᵢ`**:
`χ_q (Q(z)₍ₙ₎) = Res tⁿ Q(q) dt`. -/
@[simp]
theorem centralCharacter_mode_lift {R : Type*} [CommRing R] [Algebra K R] (q : ι → R⸨X⸩) (n : ℤ)
    (Q : DifferentialPolynomial K ι) :
    h.centralCharacter hP hs q
        ((centerModeFamily Φ hΦ hΦs a).mode n (DifferentialPolynomial.lift T z Q)) =
      (DifferentialPolynomial.lift (relativeLaurentSeriesDerivation K R) q Q).coeff (-1 - n) := by
  rw [centralCharacter_apply, centerEquiv_symm_mode_lift, DifferentialPolynomial.eval_mode]

/-- The value of `χ_q` at the mode `(zᵢ)₍ₙ₎` is the coefficient of `q i` in degree `-1 - n`. -/
@[simp]
theorem centralCharacter_mode_generator {R : Type*} [CommRing R] [Algebra K R] (q : ι → R⸨X⸩)
    (n : ℤ) (i : ι) :
    h.centralCharacter hP hs q ((centerModeFamily Φ hΦ hΦs a).mode n (z i)) =
      (q i).coeff (-1 - n) := by
  simpa using h.centralCharacter_mode_lift hP hs q n (MvPolynomial.X (i, 0))

include h hP hs in
/-- **Topologically free generators of the center of `Û` are free generators of the center of the
vertex algebra.** Suppose that the modes of the central states `zᵢ` have jet symbols with
algebraically independent jet coordinates, and that the homomorphism from the functions on tuples of
Laurent series to the center of `Û` is surjective. Then the differential algebra of central states
is freely generated by the `zᵢ`. -/
theorem lift_bijective :
    Function.Bijective (DifferentialPolynomial.lift T z) := by
  have : CharZero K := .of_hasUniqueDiv K (VacuumModule Φ hΦ hΦs a)
  let _ : Algebra ℚ K := DivisionRing.toRatAlgebra
  let e := DifferentialPolynomial.modeNegOneEquiv K ι
  refine ⟨(injective_iff_map_eq_zero _).2 fun Q hQ ↦ (map_eq_zero_iff e e.injective).1 ?_,
    fun v ↦ ?_⟩
  · have h0 := h.centerHom_mode (-1) Q
    rw [hQ, map_zero] at h0
    simp [e, (map_eq_zero_iff _ (h.centerHom_injective hP)).1 h0]
  · -- The mode `v₍₋₁₎` is the image of a function `f`. On power series `f` is `Q[-1]` for some `Q`,
    -- so `v₍₋₁₎` and `Q(z)₍₋₁₎` agree in `U / I₀`, and they create the same state from the vacuum.
    obtain ⟨f, hf⟩ := hs ((centerModeFamily Φ hΦ hΦs a).mode (-1) v)
    obtain ⟨Q, hQ⟩ := e.surjective (LaurentCoordinateAlgebra.proj 0 f)
    refine ⟨Q, (sub_eq_zero.1 (Subtype.ext ?_)).symm⟩
    have hmem := (h.centerHom_mem_centerOrderIdeal_iff hP (N := 0)
      (x := f - DifferentialPolynomial.mode (-1) Q)).2 <| by
        rw [show (fun i ↦ d i * 0) = fun _ ↦ 0 from funext fun i ↦ mul_zero _,
          LaurentCoordinateAlgebra.multiProj_const, map_sub, sub_eq_zero, ← hQ,
          DifferentialPolynomial.modeNegOneEquiv_apply]
    rw [map_sub, hf, h.centerHom_mode, ← LinearMap.map_sub] at hmem
    simpa using limSmul_vacuum_eq_zero_iff.2 (mem_centerOrderIdeal_iff_coe_mem.1 hmem)

/-- **The central character of a homomorphism of differential algebras.** Let `φ` be a homomorphism
of differential algebras from the center of the vertex algebra to the Laurent series over `R`. The
character `χ_q` for the tuple `q i = φ(zᵢ)` sends the mode `v₍ₙ₎` of every central state `v` to the
coefficient of `φ(v)` in degree `-1 - n`. -/
theorem centralCharacter_mode {R : Type*} [CommRing R] [Algebra K R] (φ : 𝔷 →ₐ[K] R⸨X⸩)
    (hφ : ∀ v, φ (T v) = relativeLaurentSeriesDerivation K R (φ v)) (n : ℤ) (v : 𝔷) :
    h.centralCharacter hP hs (fun i ↦ φ (z i)) ((centerModeFamily Φ hΦ hΦs a).mode n v) =
      (φ v).coeff (-1 - n) := by
  obtain ⟨Q, rfl⟩ := (h.lift_bijective hP hs).2 v
  rw [centralCharacter_mode_lift, DifferentialPolynomial.map_lift _ φ hφ]

/-- **The center of `Û` is the completed mode algebra of the center of the vertex algebra**, if the
modes of the central states `zᵢ` have jet symbols with algebraically independent jet coordinates and
the homomorphism from the functions on tuples of Laurent series to the center is surjective. The
universal mode of index `n` of a central state `v` corresponds to `v₍ₙ₎`. -/
def modeAlgebraEquiv : (T).ModeAlgebra ≃A[K] Z :=
  (DifferentialPolynomial.modeAlgebraEquivOfBijective (h.lift_bijective hP hs)).trans
    (h.centerEquiv hP hs)

@[simp]
theorem modeAlgebraEquiv_mode (n : ℤ) (v : 𝔷) :
    h.modeAlgebraEquiv hP hs ((ModeAlgebra.modes T).mode n v) =
      (centerModeFamily Φ hΦ hΦs a).mode n v := by
  obtain ⟨Q, rfl⟩ := (h.lift_bijective hP hs).2 v
  rw [modeAlgebraEquiv, ContinuousAlgEquiv.trans_apply,
    DifferentialPolynomial.modeAlgebraEquivOfBijective_mode_lift, centerEquiv_apply, centerHom_mode]

/-- The inverse isomorphism sends the mode `v₍ₙ₎` in `Û` to the universal mode. -/
@[simp]
theorem modeAlgebraEquiv_symm_mode (n : ℤ) (v : 𝔷) :
    (h.modeAlgebraEquiv hP hs).symm ((centerModeFamily Φ hΦ hΦs a).mode n v) =
      (ModeAlgebra.modes T).mode n v := by
  rw [ContinuousAlgEquiv.symm_apply_eq, modeAlgebraEquiv_mode]

/-- The homomorphism underlying the isomorphism is `TauCeti.CurrentAlgebra.centerModeHom`. -/
theorem coe_modeAlgebraEquiv :
    (h.modeAlgebraEquiv hP hs : (T).ModeAlgebra →A[K] Z) = centerModeHom Φ hΦ hΦs a :=
  ModeAlgebra.continuousAlgHom_ext fun n v ↦ by simp

include h hP hs in
/-- **Central characters are homomorphisms of differential algebras to Laurent series.** Suppose
that the jet coordinates of the `Pᵢ` are algebraically independent, and that the homomorphism from
the functions on tuples of Laurent series to the center is surjective. For a discrete commutative
`K`-algebra `R` the continuous characters `χ` of the center of `Û` with values in `R` correspond to
the homomorphisms of differential algebras from the center of the vertex algebra to `R((t))`, by
`v ↦ ∑ₙ χ(v₍ₙ₎) t^(-n-1)`. -/
theorem laurentEquiv_map_bijective (R : Type*) [CommRing R] [Algebra K R] [TopologicalSpace R]
    [DiscreteTopology R] :
    Function.Bijective fun χ : Z →A[K] R ↦
      ModeFamily.laurentEquiv ((centerModeFamily Φ hΦ hΦs a).map χ) :=
  ModeAlgebra.laurentEquiv_map_bijective (h.modeAlgebraEquiv hP hs) (h.modeAlgebraEquiv_mode hP hs)
    R

end Equiv

end HasJetSymbols

end TauCeti.CurrentAlgebra
