/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Transfer
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InvertibleTwo
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.DyadicDiagonal
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.DiagonalBlocks
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.LineShift
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.IsotropicSplitting
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Adelic frames of a rational isotropic splitting

Let `E` be a CM field, `V = (J, x)` and `V₀ = (J₀, x₀)` hermitian spaces with adelic frames of
signs `s` and `s₀` (`TauCeti.FramedHermitianSpace`), and `D = (k, l, ι)` a rational isotropic
splitting of `J` over `J₀` along `p` (`TauCeti.IsotropicSplitting`), that is a Witt decomposition
`E^n = l E^p ⊕ ι E^{n₀} ⊕ k E^p` with dual isotropic frames `k`, `l` and `ι* J ι = J₀`.

Read in the adelic frames, `D` becomes a splitting of the standard forms: its **adelic frames**
are `x⁻¹ k`, `x⁻¹ l` and `x⁻¹ ι x₀`, which split `diag(s)` over `diag(s₀)` at the infinite places
(`TauCeti.IsotropicSplitting.infiniteSplitting`) and `1_n` over `1_{n₀}` at the finite places
(`TauCeti.IsotropicSplitting.finiteSplitting`). Their Levi and unipotent elements give elements of
the adelic unitary group `G(s)`:

* the **adelic Levi element** `m(a, g₀)` (`TauCeti.IsotropicSplitting.adelicLevi`), for
  `a ∈ GL_p(𝔸)` and `g₀ ∈ G(s₀)`, acting by `a` on the adelic frame `k`, by `g₀` on the core and
  by `(a⁻¹)*` on the adelic frame `l`;
* the **adelic unipotent element** `n(c, b)` (`TauCeti.IsotropicSplitting.adelicUnipotent`), for
  adelic matrices `c` and `b`, fixing the adelic frame `k`.
* the **cocycle** `j c* ε c'` of their group law
  (`TauCeti.IsotropicSplitting.adelicUnipotentCocycle`);
* the element `z_D(M) = 1 + k (M - M*) k* ε` (`TauCeti.IsotropicSplitting.adelicCenter`) of the
  centre of the unipotent radical, for `M ∈ M_p(𝔸)`: in each component the shear by `M - M*`;
* the **line shift** `n_u(a) = n(x₀⁻¹ u a, 0)` (`TauCeti.IsotropicSplitting.adelicLineShift`), for
  a column `u` of the core `V₀` over `E` and an adelic row `a`: the adelic unipotent element with
  core displacement `u a`. For isotropic `u` it fixes `u` and moves a partner `v` with
  `u* J₀ v = 1` to `v + k a*`.

For an adele `e`, `TauCeti.IsotropicSplitting.frameStabilizer` is the group of the adelic points
`g` fixing the multiple `e k` of the adelic frame `k`, that is with `e (g k) = e k`.

Here `GL_p(𝔸)` and the adelic matrices are written by their archimedean and finite components.

## Main results

* `TauCeti.IsotropicSplitting.gramForm_k_col_k_col`: the columns of `k` are pairwise orthogonal.
* `TauCeti.IsotropicSplitting.infiniteSplitting_kCoord` and its five companions: the coordinates
  of the adelic frames are the rational coordinates read through the frames, `kCoord x`,
  `lCoord x` and `x₀⁻¹ ιCoord x`.
* `TauCeti.IsotropicSplitting.adelicLevi_eq_rationalEmbedding`: for rational `a` and a rational
  point `g₀ = x₀⁻¹ γ x₀`, the adelic Levi element is the rational point `x⁻¹ m(a, γ) x`, so it lies
  in `Γ_V` (`TauCeti.IsotropicSplitting.adelicLevi_mem_rationalPoints`).
* `TauCeti.IsotropicSplitting.adelicLevi_dyadicDiagonal_neg`: `m(δ_{-e}, 1) = m(δ_e, 1)⁻¹` for the
  dyadic diagonal `δ_e` (`TauCeti.dyadicDiagonal`).
* `TauCeti.IsotropicSplitting.adelicUnipotent_eq_rationalEmbedding`: for rational `c` and `b`, the
  adelic unipotent element of `(x₀⁻¹ c, b)` is the rational point `x⁻¹ n(c, b) x`, so it lies in
  `Γ_V` (`TauCeti.IsotropicSplitting.adelicUnipotent_mem_rationalPoints`).
* `TauCeti.IsotropicSplitting.adelicUnipotent_zero_mul_adelicUnipotent`: for `q` over `E`,
  multiplying `n(x₀⁻¹ c, b)` by the rational point `n(x₀⁻¹ q, 0)` adds `q` to `c` and the cocycle of
  `x₀⁻¹ q` and `x₀⁻¹ c` to `b`.
* `TauCeti.IsotropicSplitting.adelicUnipotent_mul_adelicUnipotent`: the group law
  `n(c, b) n(c', b') = n(c + c', b + j c* ε c' + b')` of the adelic unipotent elements, `ε` the
  standard form `ε = (diag(s₀), 1_{n₀})`.
* `TauCeti.IsotropicSplitting.eq_one_of_adelicLevi_eq_adelicUnipotent`: the adelic Levi elements
  meet the adelic unipotent elements only in the identity, read off the diagonal blocks
  (`TauCeti.IsotropicSplitting.diagonalBlocks`) of each component.
* `TauCeti.IsotropicSplitting.commutatorElement_adelicLevi_scalar_adelicUnipotent`: for
  `r ∈ E^×`, `⁅m(r, 1), n(c, b)⁆ = n(r* c, r r* b) n(-c, -b)`.
* `TauCeti.IsotropicSplitting.adelicLevi_mem_frameStabilizer_iff`: `m(a, g₀)` fixes `e k` exactly
  when `e a = e 1`. The elements `n(c, b)` and `z_D(M)` always fix it
  (`TauCeti.IsotropicSplitting.adelicUnipotent_mem_frameStabilizer`,
  `TauCeti.IsotropicSplitting.adelicCenter_mem_frameStabilizer`).
* `TauCeti.IsotropicSplitting.mul_adelicCenter_of_mul_k`: an element `g` with `g k = k a` satisfies
  `g z_D(M) g⁻¹ = z_D(a M a*)`. So an element fixing `k` commutes with every `z_D(M)`
  (`TauCeti.IsotropicSplitting.commute_adelicCenter_of_mem_frameStabilizer`).
* For another splitting `D₁` of the space, `z_{D₁}(M)` fixes `k` if the frames are orthogonal
  (`TauCeti.IsotropicSplitting.adelicCenter_mem_frameStabilizer_of_lCoord_mul_k`), and `n_u(a)`
  fixes the frame of `D₁` if this is `ι u`
  (`TauCeti.IsotropicSplitting.adelicLineShift_mem_frameStabilizer`). If the frame of `C` is
  `(k_A, k)`, so is its finite adelic frame
  (`TauCeti.IsotropicSplitting.finiteSplitting_k_eq_fromCols`), and if moreover the frame of `A`
  is `ι u` and `v* J₀ u = 1`, a point `n_v(a) Z` acts on it by a block lower triangular matrix
  (`TauCeti.IsotropicSplitting.finitePart_adelicLineShift_mul_mul_k_eq_k_mul_fromBlocks`).
* `TauCeti.IsotropicSplitting.adelicCenter_add`: `z_D(M + N) = z_D(M) z_D(N)`, and
  `TauCeti.IsotropicSplitting.adelicCenter_eq_one_of_isHermitian`: `z_D(M) = 1` for hermitian `M`.
* `TauCeti.IsotropicSplitting.adelicCenter_eq_adelicUnipotent_smul`: `z_D(M) = n(0, -2 j M)`.
* `TauCeti.IsotropicSplitting.adelicLineShift_mem_rationalPoints`: the line shift by a row over
  `E` lies in `Γ_V`.
* `TauCeti.IsotropicSplitting.finitePart_adelicLineShift_mul_k`: the finite component of a line
  shift fixes the finite adelic frame `x_f⁻¹ k`, so a line shift does not change how a point acts
  on it (`TauCeti.IsotropicSplitting.finitePart_adelicLineShift_mul_mul_k`).
* `TauCeti.IsotropicSplitting.adelicCenter_eq_adelicUnipotent`: `z_D(M) = n(0, -j (M - M*))`, so
  `z_D(M)` commutes with every `n(c, b)`
  (`TauCeti.IsotropicSplitting.commute_adelicCenter_adelicUnipotent`) and is a rational point for
  `M` over `E` (`TauCeti.IsotropicSplitting.adelicCenter_mem_rationalPoints`).
* `TauCeti.IsotropicSplitting.adelicLineShift_add`: `n_u(a + a') = n_u(a) n_u(a')` for isotropic
  `u`, and `TauCeti.IsotropicSplitting.adelicLineShift_mul_adelicLineShift_eq_adelicCenter_mul`:
  for isotropic `u`, `v` with `u* J₀ v = 1`, `n_v(b) n_u(a) = z_D(a* b) n_u(a) n_v(b)`.
* `TauCeti.IsotropicSplitting.rationalEmbedding_mul_adelicCenter`: a rational point `γ` with
  `γ k = k a` satisfies `γ z_D(M) γ⁻¹ = z_D(a M a*)`, and
  `TauCeti.IsotropicSplitting.mul_adelicCenter_zero_of_mul_k`: a point `g` whose finite component
  acts on the finite adelic frame by `c` satisfies `g z_D(0, N) g⁻¹ = z_D(0, c N c*)`.
* `TauCeti.IsotropicSplitting.adelicCenter_eq_mul_adelicLineShift_mul`: if `A` and `C` are
  splittings with frames `ι u` and `(ι u, k)`, then
  `z_C(M) = z_D(M₂₂) n_u(M₂₁* - M₁₂) z_A(M₁₁)`.

## Attribution

The adelic frames and the rationality statements follow `New.Space.Splitting.kAdelic`,
`New.Space.Splitting.lAdelic`, `New.Space.Splitting.iAdelic`, `New.Space.Splitting.levi`,
`New.Space.Splitting.radicalElement`, `New.Space.Splitting.levi_mem_Gamma` and
`New.Space.Splitting.radicalElement_mem_Gamma` in the file
`src/Lib/Weil/MixedModel/IsotropicSplitting.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), where the adele
ring is a single ring; here the archimedean and finite components are treated separately, through
the base change and pullback of splittings.
The stabiliser of `e k` is `New.Space.Splitting.frameStabilizer` in
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0), which descends from
grh-lean.
The centre element and the line shifts follow `New.Space.Splitting.radicalCentre` in
`grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean` and `New.Space.Splitting.lineShift` in
`grh/src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean`, of grh-lean at revision `72fead1`.
The conjugation of the finite centre is the step `h_part` of
`New.Exchange.centreCoeff_mul_radicalCentre` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0).
The conjugation of the centre by rational points is the group law used in
`New.Space.Splitting.centreCoeff_rat_mul`, the factorization of `z_C(M)` is
`New.Space.Splitting.radicalCentre_comp_fromBlocks`, and the exchange of line shifts follows
`New.Space.Splitting.lineShift_mul_lineShift_symm`, all in
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0), which descends from
grh-lean. The triviality of the Levi-unipotent intersection is adapted from
`New.Exchange.eq_one_of_levi_mem_radical` in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of the
same revision, stated there for one line and proved here through the diagonal blocks.

## References

* M.-A. Knus, *Quadratic and Hermitian forms over rings* (1991), the Witt decomposition of a
  hermitian space.
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)

/-- **The columns of the frame `k` are pairwise orthogonal** for the form of `V`, whatever the core
form of the splitting. -/
theorem gramForm_k_col_k_col {A₀ : Matrix n₀ n₀ E} (D : IsotropicSplitting V.gram A₀ p) (i j : p) :
    V.gramForm (D.k.col i) (D.k.col j) = 0 := by
  rw [FramedHermitianSpace.gramForm_apply, ← Matrix.conjTranspose_mul_mul_apply, D.gram_kk,
    Matrix.zero_apply]

/-! ### The adelic frames -/

/-- The **archimedean adelic frames** of a rational splitting `D` of `V` over `V₀`: the frames
`x_∞⁻¹ k`, `x_∞⁻¹ l` and the core embedding `x_∞⁻¹ ι x₀_∞`, a splitting of `diag(s)` over
`diag(s₀)` over the infinite adeles. -/
def infiniteSplitting :
    IsotropicSplitting (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E))
      (diagonal fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) p :=
  (D.map (f := algebraMap E (InfiniteAdeleRing E)) fun r ↦ algebraMap_star_comm r).pullback
    V.star_mul_gram_mul_fst V₀.star_mul_gram_mul_fst

/-- The **finite adelic frames** of a rational splitting `D` of `V` over `V₀`: the frames
`x_f⁻¹ k`, `x_f⁻¹ l` and the core embedding `x_f⁻¹ ι x₀_f`, a splitting of `1_n` over `1_{n₀}`
over the finite adeles. -/
def finiteSplitting : IsotropicSplitting (1 : Matrix n n 𝔸ᶠ[E]) (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) p :=
  (D.map (f := algebraMap E 𝔸ᶠ[E]) fun r ↦ algebraMap_star_comm r).pullback
    V.star_mul_gram_mul_snd V₀.star_mul_gram_mul_snd

@[simp]
theorem infiniteSplitting_k :
    D.infiniteSplitting.k =
      (V.frame.1 : Matrix n n (InfiniteAdeleRing E))⁻¹ * D.k.map (algebraMap E _) := by
  rw [infiniteSplitting, pullback_k, map_k]

@[simp]
theorem infiniteSplitting_l :
    D.infiniteSplitting.l =
      (V.frame.1 : Matrix n n (InfiniteAdeleRing E))⁻¹ * D.l.map (algebraMap E _) := by
  rw [infiniteSplitting, pullback_l, map_l]

@[simp]
theorem infiniteSplitting_ι :
    D.infiniteSplitting.ι = (V.frame.1 : Matrix n n (InfiniteAdeleRing E))⁻¹ *
      (D.ι.map (algebraMap E _) * (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))) := by
  rw [infiniteSplitting, pullback_ι, map_ι]

@[simp]
theorem finiteSplitting_k :
    D.finiteSplitting.k = (V.frame.2 : Matrix n n 𝔸ᶠ[E])⁻¹ * D.k.map (algebraMap E _) := by
  rw [finiteSplitting, pullback_k, map_k]

@[simp]
theorem finiteSplitting_l :
    D.finiteSplitting.l = (V.frame.2 : Matrix n n 𝔸ᶠ[E])⁻¹ * D.l.map (algebraMap E _) := by
  rw [finiteSplitting, pullback_l, map_l]

@[simp]
theorem finiteSplitting_ι :
    D.finiteSplitting.ι = (V.frame.2 : Matrix n n 𝔸ᶠ[E])⁻¹ *
      (D.ι.map (algebraMap E _) * (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])) := by
  rw [finiteSplitting, pullback_ι, map_ι]

/-! The coordinates of the adelic frames are the rational coordinates read through the frames.
They are not `@[simp]`: the frame coordinates are the normal form of the adelic coordinate
vectors (`TauCeti.IsotropicSplitting.kCoordVec`), whose lemmas rest on the duality of the frames
with their own coordinates. -/

/-- The coordinate along `k` of the archimedean adelic frames is `kCoord x_∞`. -/
theorem infiniteSplitting_kCoord :
    D.infiniteSplitting.kCoord =
      D.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n (InfiniteAdeleRing E)) := by
  rw [infiniteSplitting, pullback_kCoord, map_kCoord]

/-- The coordinate along `l` of the archimedean adelic frames is `lCoord x_∞`. -/
theorem infiniteSplitting_lCoord :
    D.infiniteSplitting.lCoord =
      D.lCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n (InfiniteAdeleRing E)) := by
  rw [infiniteSplitting, pullback_lCoord, map_lCoord]

/-- The coordinate along the core of the archimedean adelic frames is `x₀_∞⁻¹ ιCoord x_∞`. -/
theorem infiniteSplitting_ιCoord :
    D.infiniteSplitting.ιCoord = (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
      D.ιCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n (InfiniteAdeleRing E)) := by
  rw [infiniteSplitting, pullback_ιCoord, map_ιCoord]

/-- The coordinate along `k` of the finite adelic frames is `kCoord x_f`. -/
theorem finiteSplitting_kCoord :
    D.finiteSplitting.kCoord = D.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n 𝔸ᶠ[E]) := by
  rw [finiteSplitting, pullback_kCoord, map_kCoord]

/-- The coordinate along `l` of the finite adelic frames is `lCoord x_f`. -/
theorem finiteSplitting_lCoord :
    D.finiteSplitting.lCoord = D.lCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n 𝔸ᶠ[E]) := by
  rw [finiteSplitting, pullback_lCoord, map_lCoord]

/-- The coordinate along the core of the finite adelic frames is `x₀_f⁻¹ ιCoord x_f`. -/
theorem finiteSplitting_ιCoord :
    D.finiteSplitting.ιCoord = (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ *
      D.ιCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n 𝔸ᶠ[E]) := by
  rw [finiteSplitting, pullback_ιCoord, map_ιCoord]

/-! ### Adelic Levi elements -/

/-- The **adelic Levi homomorphism** `m : GL_p(𝔸) × G(s₀) →* G(s)` of a rational splitting:
`m(a, g₀)` acts by `a` on the adelic frame `k`, by `g₀` on the core and by `(a⁻¹)*` on the adelic
frame `l`. Here `a ∈ GL_p(𝔸)` is given by its archimedean and finite components. -/
def adelicLevi :
    (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀ →* adelicUnitaryGroup E s :=
  let M := (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀
  let a : M →* GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E] := MonoidHom.fst _ _
  let g₀ : M →* adelicUnitaryGroup E s₀ := MonoidHom.snd _ _
  let mInf := D.infiniteSplitting.levi.comp
    (((MonoidHom.fst _ _).comp a).prod ((adelicUnitaryGroup.infinitePart E s₀).comp g₀))
  let mFin := (MulEquiv.subgroupCongr unitaryGroupOf_one).toMonoidHom.comp
    (D.finiteSplitting.levi.comp (((MonoidHom.snd _ _).comp a).prod
      ((MulEquiv.subgroupCongr unitaryGroupOf_one.symm).toMonoidHom.comp
        ((adelicUnitaryGroup.finitePart E s₀).comp g₀))))
  (Subgroup.prodEquiv _ _).symm.toMonoidHom.comp (mInf.prod mFin)

/-- The archimedean component of the adelic Levi element of `((a_∞, a_f), g₀)` is the Levi element
of `(a_∞, g₀_∞)` for the archimedean adelic frames. -/
@[simp]
theorem adelicLevi_fst (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    (D.adelicLevi x : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 =
      D.infiniteSplitting.levi (x.1.1, adelicUnitaryGroup.infinitePart E s₀ x.2) :=
  (rfl)

/-- The finite component of the adelic Levi element of `((a_∞, a_f), g₀)` is the Levi element of
`(a_f, g₀_f)` for the finite adelic frames, `g₀_f` read in the unitary group of `1_{n₀}`. -/
@[simp]
theorem adelicLevi_snd (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    (D.adelicLevi x : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 =
      D.finiteSplitting.levi (x.1.2, MulEquiv.subgroupCongr unitaryGroupOf_one.symm
        (adelicUnitaryGroup.finitePart E s₀ x.2)) :=
  (rfl)

/-- The adelic Levi element of the dyadic diagonal `δ_{-e}` is the inverse of that of `δ_e`. -/
theorem adelicLevi_dyadicDiagonal_neg (e : p → ℤ) :
    D.adelicLevi (dyadicDiagonal E (-e), 1) = (D.adelicLevi (dyadicDiagonal E e, 1))⁻¹ := by
  rw [dyadicDiagonal_neg, ← map_inv]
  simp only [Prod.inv_mk, inv_one]

/-- **Rational Levi elements are rational points.** For `a ∈ GL_p(E)` and `γ ∈ U(J₀)(E⁺)`, the
adelic Levi element of `(a, x₀⁻¹ γ x₀)` is the image `x⁻¹ m(a, γ) x` of the Levi element of the
rational splitting. -/
theorem adelicLevi_eq_rationalEmbedding (a : GL p E) (γ : unitaryGroupOf V₀.gram) :
    D.adelicLevi ((GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a,
        GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a), V₀.rationalEmbedding γ) =
      V.rationalEmbedding (D.levi (a, γ)) := by
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · rw [adelicLevi_fst, infiniteSplitting, val_levi_pullback (g₀ := ⟨_, map_mem_unitaryGroupOf
      (fun r ↦ algebraMap_star_comm r) γ.property⟩),
      val_levi_map _ _ _ (GeneralLinearGroup.val_map_apply _ _)]
    · simp only [FramedHermitianSpace.coe_rationalEmbedding, Units.val_mul, coe_units_inv,
        GeneralLinearGroup.val_map_apply]
    · simp only [FramedHermitianSpace.infinitePart_rationalEmbedding,
        FramedHermitianSpace.coe_infiniteRationalEmbedding, Units.val_mul, coe_units_inv,
        GeneralLinearGroup.val_map_apply]
  · rw [adelicLevi_snd, finiteSplitting, val_levi_pullback (g₀ := ⟨_, map_mem_unitaryGroupOf
      (fun r ↦ algebraMap_star_comm r) γ.property⟩),
      val_levi_map _ _ _ (GeneralLinearGroup.val_map_apply _ _)]
    · simp only [FramedHermitianSpace.coe_rationalEmbedding, Units.val_mul, coe_units_inv,
        GeneralLinearGroup.val_map_apply]
    · simp only [FramedHermitianSpace.finitePart_rationalEmbedding, MulEquiv.subgroupCongr_apply,
        FramedHermitianSpace.coe_finiteRationalEmbedding, Units.val_mul, coe_units_inv,
        GeneralLinearGroup.val_map_apply]

/-- **Rational Levi elements lie in `Γ_V`**: for `a ∈ GL_p(E)` and `g₀ ∈ Γ_{V₀}`, the adelic Levi
element of `(a, g₀)` is a rational point of `V`. -/
theorem adelicLevi_mem_rationalPoints (a : GL p E) {g₀ : adelicUnitaryGroup E s₀}
    (hg₀ : g₀ ∈ V₀.rationalPoints) :
    D.adelicLevi ((GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) a,
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) a), g₀) ∈ V.rationalPoints := by
  rw [FramedHermitianSpace.rationalPoints_def, MonoidHom.mem_range] at hg₀ ⊢
  obtain ⟨γ, rfl⟩ := hg₀
  exact ⟨_, (D.adelicLevi_eq_rationalEmbedding a γ).symm⟩

/-- The adelic Levi element `m(a, g₀)` depends continuously on `(a, g₀)`. -/
@[fun_prop]
theorem continuous_adelicLevi :
    Continuous fun x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀ ↦
      D.adelicLevi x := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact ((D.infiniteSplitting.continuous_levi.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((adelicUnitaryGroup.continuous_infinitePart s₀).comp continuous_snd))).subtypeVal).congr
      fun x ↦ (D.adelicLevi_fst x).symm
  · have hfin : Continuous fun g₀ : adelicUnitaryGroup E s₀ ↦
        (MulEquiv.subgroupCongr (unitaryGroupOf_one (R := 𝔸ᶠ[E]) (n := n₀)).symm)
          (adelicUnitaryGroup.finitePart E s₀ g₀) :=
      ((Subgroup.continuous_inclusion (unitaryGroupOf_one (R := 𝔸ᶠ[E]) (n := n₀)).ge).comp
        (adelicUnitaryGroup.continuous_finitePart s₀)).congr fun g₀ ↦
        Subtype.ext (by simp only [Function.comp_apply, Subgroup.coe_inclusion,
          MulEquiv.subgroupCongr_apply])
    exact ((D.finiteSplitting.continuous_levi.comp
      ((continuous_snd.comp continuous_fst).prodMk (hfin.comp continuous_snd))).subtypeVal).congr
      fun x ↦ (D.adelicLevi_snd x).symm

/-! ### Adelic unipotent elements -/

variable {j : Eˣ}
  (hj : star (j : E) = -j)

/-- The **adelic unipotent element** `n(c, b)` of a rational splitting, for adelic matrices
`c ∈ M_{n₀ × p}(𝔸)` and `b ∈ M_p(𝔸)` given by their archimedean and finite components: in each
component the unipotent element of the adelic frames, which fixes the adelic frame `k`. Here `j`
is a unit of `E` with `star j = -j`, read in the infinite and in the finite adeles, and `⅟2` is
the inverse of two transported from `E` to both (`NumberField.InfiniteAdeleRing.instInvertibleTwo`,
`IsDedekindDomain.FiniteAdeleRing.instInvertibleTwo`). Only `b + bᴴ` matters, componentwise; see
`TauCeti.IsotropicSplitting.unipotent_eq_unipotent_iff`. -/
def adelicUnipotent (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) : adelicUnitaryGroup E s :=
  (Subgroup.prodEquiv _ _).symm
    (D.infiniteSplitting.unipotent (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.1 b.1,
      MulEquiv.subgroupCongr unitaryGroupOf_one
        (D.finiteSplitting.unipotent (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.2 b.2))

/-- The archimedean component of the adelic unipotent element of `(c, b)` is the unipotent element
of `(c_∞, b_∞)` for the archimedean adelic frames. -/
@[simp]
theorem adelicUnipotent_fst (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    (D.adelicUnipotent hj c b : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 =
      D.infiniteSplitting.unipotent (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.1 b.1 :=
  (rfl)

/-- The finite component of the adelic unipotent element of `(c, b)` is the unipotent element of
`(c_f, b_f)` for the finite adelic frames. -/
@[simp]
theorem adelicUnipotent_snd (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    (D.adelicUnipotent hj c b : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 =
      D.finiteSplitting.unipotent (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.2 b.2 :=
  (rfl)

/-- The finite component of `n(c, b) m(a, g₀)` sends the finite core frame `ι` to
`(ι + k c_fᴴ) g₀_f`. -/
theorem adelicUnipotent_mul_adelicLevi_snd_mul_finiteSplitting_ι
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀) :
    (((D.adelicUnipotent hj c b * D.adelicLevi (a, g₀) : adelicUnitaryGroup E s) :
        GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.ι =
      (D.finiteSplitting.ι + D.finiteSplitting.k * c.2ᴴ) *
        ((g₀ : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 : Matrix n₀ n₀ 𝔸ᶠ[E]) := by
  rw [Subgroup.coe_mul, Prod.snd_mul, adelicUnipotent_snd, adelicLevi_snd, Units.val_mul,
    Matrix.mul_assoc, levi_mul_ι, ← Matrix.mul_assoc, unipotent_mul_ι, Matrix.mul_one,
    MulEquiv.subgroupCongr_apply, adelicUnitaryGroup.coe_finitePart]

variable (s₀ j) in
/-- The **cocycle of the adelic unipotent elements**: the matrix `j c* ε c'` that the product
`n(c, b) n(c', b')` adds to `b + b'`, with `ε = diag(s₀)` at the infinite places and `ε = 1` at the
finite places. -/
def adelicUnipotentCocycle (c c' : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) :
    Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] :=
  (algebraMap E (InfiniteAdeleRing E) j •
      (c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) * c'.1),
    algebraMap E 𝔸ᶠ[E] j • (c.2ᴴ * c'.2))

omit [Fintype p] [DecidableEq p] in
/-- The definition of the cocycle `j c* ε c'`. -/
theorem adelicUnipotentCocycle_def
    (c c' : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) :
    adelicUnipotentCocycle s₀ j c c' =
      (algebraMap E (InfiniteAdeleRing E) j •
          (c.1ᴴ * diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) * c'.1),
        algebraMap E 𝔸ᶠ[E] j • (c.2ᴴ * c'.2)) :=
  (rfl)

omit [Fintype p] [DecidableEq p] in
/-- The cocycle vanishes when its first argument is `0`. -/
@[simp]
theorem adelicUnipotentCocycle_zero_left
    (c' : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) :
    adelicUnipotentCocycle s₀ j 0 c' = 0 := by
  simp only [adelicUnipotentCocycle_def, Prod.fst_zero, Prod.snd_zero, conjTranspose_zero,
    Matrix.zero_mul, smul_zero, Prod.mk_zero_zero]

omit [Fintype p] [DecidableEq p] in
/-- The cocycle vanishes when its second argument is `0`. -/
@[simp]
theorem adelicUnipotentCocycle_zero_right
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]) :
    adelicUnipotentCocycle s₀ j c 0 = 0 := by
  simp only [adelicUnipotentCocycle_def, Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero, smul_zero,
    Prod.mk_zero_zero]

/-- **The group law of the adelic unipotent elements**:
`n(c, b) n(c', b') = n(c + c', b + j c* ε c' + b')`, where `j c* ε c'` is the cocycle
`TauCeti.IsotropicSplitting.adelicUnipotentCocycle`. -/
theorem adelicUnipotent_mul_adelicUnipotent
    (c c' : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b b' : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicUnipotent hj c b * D.adelicUnipotent hj c' b' =
      D.adelicUnipotent hj (c + c') (b + adelicUnipotentCocycle s₀ j c c' + b') := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp only [Subgroup.coe_mul, Prod.fst_mul, adelicUnipotent_fst, Prod.fst_add,
      adelicUnipotentCocycle_def]
    have h := congrArg Subtype.val (D.infiniteSplitting.unipotent_mul_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.1 c'.1 b.1 b'.1)
    simp only [Units.coe_map, MonoidHom.coe_ofClass] at h
    exact h
  · simp only [Subgroup.coe_mul, Prod.snd_mul, adelicUnipotent_snd, Prod.snd_add,
      adelicUnipotentCocycle_def]
    have h := congrArg Subtype.val (D.finiteSplitting.unipotent_mul_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj) c.2 c'.2 b.2 b'.2)
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Matrix.mul_one] at h
    exact h

/-- The adelic unipotent element with zero parameters is the identity. -/
@[simp]
theorem adelicUnipotent_zero_zero : D.adelicUnipotent hj 0 0 = 1 := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp only [adelicUnipotent_fst, adelicUnipotent_snd, Prod.fst_zero, Prod.snd_zero,
      unipotent_zero_zero, Subgroup.coe_one, Prod.fst_one, Prod.snd_one]

/-- Inversion negates both parameters of an adelic unipotent element. -/
theorem adelicUnipotent_inv
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    (D.adelicUnipotent hj c b)⁻¹ = D.adelicUnipotent hj (-c) (-b) := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp only [Subgroup.coe_inv, Prod.fst_inv, Prod.snd_inv, adelicUnipotent_fst,
      adelicUnipotent_snd, Prod.fst_neg, Prod.snd_neg] <;>
    simp only [← Subgroup.coe_inv, unipotent_inv]

/-- Two adelic unipotent elements agree exactly when their core parameters and the Hermitian
parts of their second parameters agree componentwise. -/
theorem adelicUnipotent_eq_adelicUnipotent_iff
    {c c' : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]}
    {b b' : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]} :
    D.adelicUnipotent hj c b = D.adelicUnipotent hj c' b' ↔
      c = c' ∧ b.1 + b.1ᴴ = b'.1 + b'.1ᴴ ∧ b.2 + b.2ᴴ = b'.2 + b'.2ᴴ := by
  rw [Subtype.ext_iff, Prod.ext_iff]
  simp only [adelicUnipotent_fst, adelicUnipotent_snd, Subtype.val_inj,
    unipotent_eq_unipotent_iff, Prod.ext_iff]
  tauto

/-- Adelic Levi elements normalize adelic unipotent elements by changing their parameters
componentwise: `m(a, g₀) n(c, b) m(a, g₀)⁻¹ = n(g₀ c aᴴ, a b aᴴ)`. -/
theorem adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicLevi x * D.adelicUnipotent hj c b * (D.adelicLevi x)⁻¹ =
      D.adelicUnipotent hj
        (((x.2 : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).1 : Matrix n₀ n₀ _) * c.1 *
            (x.1.1 : Matrix p p _)ᴴ,
          ((x.2 : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 : Matrix n₀ n₀ _) * c.2 *
            (x.1.2 : Matrix p p _)ᴴ)
        ((x.1.1 : Matrix p p _) * b.1 * (x.1.1 : Matrix p p _)ᴴ,
          (x.1.2 : Matrix p p _) * b.2 * (x.1.2 : Matrix p p _)ᴴ) := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv,
      Prod.snd_inv, adelicLevi_fst, adelicLevi_snd, adelicUnipotent_fst, adelicUnipotent_snd] <;>
    simp only [← Subgroup.coe_mul, ← Subgroup.coe_inv, levi_mul_unipotent_mul_inv_levi] <;>
    simp only [MulEquiv.subgroupCongr_apply, adelicUnitaryGroup.coe_infinitePart,
      adelicUnitaryGroup.coe_finitePart]

/-- **The Levi elements meet the unipotent elements only in the identity**: if the adelic Levi
element of `x` is an adelic unipotent element, then `x = 1`. -/
theorem eq_one_of_adelicLevi_eq_adelicUnipotent
    {x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀}
    {c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E]}
    {b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]}
    (h : D.adelicLevi x = D.adelicUnipotent hj c b) : x = 1 := by
  -- In each component, the Levi element equals a unipotent element, so its parameters are trivial.
  have h_inf : (x.1.1, adelicUnitaryGroup.infinitePart E s₀ x.2) = 1 := by
    have h₁ := congrArg (fun g : adelicUnitaryGroup E s ↦
      (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1) h
    simp only [adelicLevi_fst, adelicUnipotent_fst] at h₁
    exact D.infiniteSplitting.eq_one_of_levi_eq_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj) (Subtype.ext h₁)
  have h_fin : (x.1.2, MulEquiv.subgroupCongr unitaryGroupOf_one.symm
      (adelicUnitaryGroup.finitePart E s₀ x.2)) = 1 := by
    have h₂ := congrArg (fun g : adelicUnitaryGroup E s ↦
      (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2) h
    simp only [adelicLevi_snd, adelicUnipotent_snd] at h₂
    exact D.finiteSplitting.eq_one_of_levi_eq_unipotent
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj) (Subtype.ext h₂)
  rw [Prod.mk_eq_one] at h_inf h_fin
  rw [MulEquivClass.map_eq_one_iff] at h_fin
  refine Prod.ext (Prod.ext h_inf.1 h_fin.1) (Subtype.ext (Prod.ext ?_ ?_))
  · simpa using congrArg Subtype.val h_inf.2
  · simpa using congrArg Subtype.val h_fin.2

open scoped commutatorElement in
/-- **The commutator of a scalar Levi element with a unipotent element**: for `r ∈ E^×`, the
commutator of the adelic Levi element `m(r, 1)` with `n(c, b)` is `n(r* c, r r* b) n(-c, -b)`. -/
theorem commutatorElement_adelicLevi_scalar_adelicUnipotent (r : Eˣ)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    ⁅D.adelicLevi ((GeneralLinearGroup.scalar p
        (Units.map (algebraMap E (InfiniteAdeleRing E)).toMonoidHom r),
        GeneralLinearGroup.scalar p (Units.map (algebraMap E 𝔸ᶠ[E]).toMonoidHom r)), 1),
      D.adelicUnipotent hj c b⁆ =
      D.adelicUnipotent hj (algebraMap E (InfiniteAdeleRing E) (star (r : E)) • c.1,
          algebraMap E 𝔸ᶠ[E] (star (r : E)) • c.2)
        (algebraMap E (InfiniteAdeleRing E) ((r : E) * star (r : E)) • b.1,
          algebraMap E 𝔸ᶠ[E] ((r : E) * star (r : E)) • b.2) * D.adelicUnipotent hj (-c) (-b) := by
  rw [commutatorElement_def, D.adelicLevi_mul_adelicUnipotent_mul_inv_adelicLevi,
    D.adelicUnipotent_inv]
  congr 2 <;> simp only [GeneralLinearGroup.coe_scalar, Units.coe_map,
      RingHom.coe_toMonoidHom, scalar_apply, diagonal_conjTranspose,
      OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, Units.val_one, Matrix.one_mul,
      Prod.ext_iff] <;>
    refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩ <;>
    simp only [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
      ← algebraMap_star_comm, map_mul] <;> ring

/-- **Rational unipotent elements are rational points.** For matrices `c` and `b` over `E`, the
adelic unipotent element of `(x₀⁻¹ c, b)` is the image `x⁻¹ n(c, b) x` of the unipotent element of
the rational splitting. -/
theorem adelicUnipotent_eq_rationalEmbedding (c : Matrix n₀ p E) (b : Matrix p p E) :
    D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.map (algebraMap E _),
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.map (algebraMap E _))
        (b.map (algebraMap E _), b.map (algebraMap E _)) =
      V.rationalEmbedding (D.unipotent hj c b) := by
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · rw [adelicUnipotent_fst, infiniteSplitting, val_unipotent_pullback,
      val_unipotent_map _ _ hj]
    simp only [FramedHermitianSpace.coe_rationalEmbedding, Units.val_mul, coe_units_inv,
      GeneralLinearGroup.val_map_apply]
  · rw [adelicUnipotent_snd, finiteSplitting, val_unipotent_pullback, val_unipotent_map _ _ hj]
    simp only [FramedHermitianSpace.coe_rationalEmbedding, Units.val_mul, coe_units_inv,
      GeneralLinearGroup.val_map_apply]

/-- **Rational unipotent elements lie in `Γ_V`**: for matrices `c` and `b` over `E`, the adelic
unipotent element of `(x₀⁻¹ c, b)` is a rational point of `V`. -/
theorem adelicUnipotent_mem_rationalPoints (c : Matrix n₀ p E) (b : Matrix p p E) :
    D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.map (algebraMap E _),
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.map (algebraMap E _))
        (b.map (algebraMap E _), b.map (algebraMap E _)) ∈ V.rationalPoints := by
  rw [FramedHermitianSpace.rationalPoints_def, MonoidHom.mem_range]
  exact ⟨_, (D.adelicUnipotent_eq_rationalEmbedding hj c b).symm⟩

/-- **Rational unipotent elements with trivial second parameter**: for a matrix `c` over `E`, the
adelic unipotent element of `(x₀⁻¹ c, 0)` is a rational point of `V`. -/
theorem adelicUnipotent_zero_mem_rationalPoints (c : Matrix n₀ p E) :
    D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.map (algebraMap E _),
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.map (algebraMap E _)) 0 ∈ V.rationalPoints := by
  simpa only [Matrix.map_zero _ (map_zero _), ← Prod.zero_eq_mk] using
    D.adelicUnipotent_mem_rationalPoints hj c 0

/-- **Translation by a rational unipotent element.** Multiplying `n(x₀⁻¹ c, b)` on the left by the
rational point `n(x₀⁻¹ q, 0)`, for a matrix `q` over `E`, adds `q` to `c` and the cocycle of
`x₀⁻¹ q` and `x₀⁻¹ c` to `b`. -/
theorem adelicUnipotent_zero_mul_adelicUnipotent (q : Matrix n₀ p E)
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicUnipotent hj
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * q.map (algebraMap E _),
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * q.map (algebraMap E _)) 0 *
        D.adelicUnipotent hj
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.1,
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.2) b =
      D.adelicUnipotent hj
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
            (c + (q.map (algebraMap E _), q.map (algebraMap E _))).1,
          (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ *
            (c + (q.map (algebraMap E _), q.map (algebraMap E _))).2)
        (adelicUnipotentCocycle s₀ j
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * q.map (algebraMap E _),
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * q.map (algebraMap E _))
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * c.1,
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * c.2) + b) := by
  rw [adelicUnipotent_mul_adelicUnipotent]
  congr 1
  · simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Prod.mk_add_mk, add_comm]
  · rw [zero_add]

/-! ### The stabiliser of a multiple of the frame -/

/-- For an adele `e`, the group of the `g ∈ G(V)` with `g (e k) = e k`, for the adelic frame `k` of
`D`. -/
def frameStabilizer (e : 𝔸[E]) :
    Subgroup (adelicUnitaryGroup E s) :=
  ((MulAction.stabilizer (GL n (InfiniteAdeleRing E)) (e.1 • D.infiniteSplitting.k)).prod
    (MulAction.stabilizer (GL n 𝔸ᶠ[E]) (e.2 • D.finiteSplitting.k))).subgroupOf _

/-- `g` lies in the stabiliser of `e k` when `g (e k) = e k` at the infinite and at the finite
places. -/
theorem mem_frameStabilizer_iff {e : 𝔸[E]} {g : adelicUnitaryGroup E s} :
    g ∈ D.frameStabilizer e ↔
      ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E)) *
          (e.1 • D.infiniteSplitting.k) = e.1 • D.infiniteSplitting.k ∧
        ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E]) *
          (e.2 • D.finiteSplitting.k) = e.2 • D.finiteSplitting.k := by
  simp only [frameStabilizer, Subgroup.mem_subgroupOf, Subgroup.mem_prod,
    MulAction.mem_stabilizer_iff, GeneralLinearGroup.smul_def]

/-- `g` lies in the stabiliser of `e k` when `g k` and `k` become equal after multiplication by `e`,
at the infinite and at the finite places. If `e` is `1` at some places and `0` at the others, this
is the condition that `g` fixes `k` at the former. -/
theorem mem_frameStabilizer_iff_smul_mul_eq {e : 𝔸[E]} {g : adelicUnitaryGroup E s} :
    g ∈ D.frameStabilizer e ↔
      e.1 • (((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E)) *
          D.infiniteSplitting.k) = e.1 • D.infiniteSplitting.k ∧
        e.2 • (((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E]) *
          D.finiteSplitting.k) = e.2 • D.finiteSplitting.k := by
  rw [mem_frameStabilizer_iff, Matrix.mul_smul, Matrix.mul_smul]

/-- An element fixing the adelic frame `k` fixes `e k` for every adele `e`. -/
theorem mem_frameStabilizer_of_mul_k {g : adelicUnitaryGroup E s}
    (h₁ : ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E)) *
      D.infiniteSplitting.k = D.infiniteSplitting.k)
    (h₂ : ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k) (e : 𝔸[E]) : g ∈ D.frameStabilizer e := by
  rw [mem_frameStabilizer_iff, Matrix.mul_smul, Matrix.mul_smul, h₁, h₂]
  exact ⟨rfl, rfl⟩

/-- An adelic Levi element `m(a, g₀)` acts on `k` by `a`, so it fixes `e k` exactly when
`e a = e 1`. -/
@[simp]
theorem adelicLevi_mem_frameStabilizer_iff {e : 𝔸[E]}
    {x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀} :
    D.adelicLevi x ∈ D.frameStabilizer e ↔
      e.1 • (x.1.1 : Matrix p p (InfiniteAdeleRing E)) = e.1 • 1 ∧
        e.2 • (x.1.2 : Matrix p p 𝔸ᶠ[E]) = e.2 • 1 := by
  rw [mem_frameStabilizer_iff_smul_mul_eq, adelicLevi_fst, adelicLevi_snd, levi_mul_k, levi_mul_k]
  -- `k` can be cancelled on the left, since `k` has the left inverse `kCoord`
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Matrix.mul_smul, kCoord_mul_k_mul, kCoord_mul_k] using
      congrArg (D.infiniteSplitting.kCoord * ·) h
  · rw [← Matrix.mul_smul, h, Matrix.mul_smul, Matrix.mul_one]
  · simpa only [Matrix.mul_smul, kCoord_mul_k_mul, kCoord_mul_k] using
      congrArg (D.finiteSplitting.kCoord * ·) h
  · rw [← Matrix.mul_smul, h, Matrix.mul_smul, Matrix.mul_one]

/-- The adelic unipotent elements of `D` fix its frame `k`, so they fix `e k` for every adele
`e`. -/
@[simp]
theorem adelicUnipotent_mem_frameStabilizer (e : 𝔸[E])
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicUnipotent hj c b ∈ D.frameStabilizer e :=
  D.mem_frameStabilizer_of_mul_k (by rw [adelicUnipotent_fst, unipotent_mul_k])
    (by rw [adelicUnipotent_snd, unipotent_mul_k]) e

/-! ### The centre of the unipotent radical -/

/-- The element `z_D(M) = 1 + k (M - M*) k* ε` of the centre of the unipotent radical of the
stabiliser of the adelic frame `k`, for `M ∈ M_p(𝔸)` given by its archimedean and finite
components: in each component the shear by the skew-hermitian matrix `M - M*`. -/
def adelicCenter (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    adelicUnitaryGroup E s :=
  (Subgroup.prodEquiv _ _).symm
    (D.infiniteSplitting.shear (M.1 - M.1ᴴ) (by simp [neg_sub]),
      MulEquiv.subgroupCongr unitaryGroupOf_one
        (D.finiteSplitting.shear (M.2 - M.2ᴴ) (by simp [neg_sub])))

/-- The archimedean component of `z_D(M)` is the shear by `M_∞ - M_∞*` for the archimedean
adelic frames. -/
@[simp]
theorem adelicCenter_fst (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    (D.adelicCenter M : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 =
      D.infiniteSplitting.shear (M.1 - M.1ᴴ) (by simp [neg_sub]) :=
  (rfl)

/-- The finite component of `z_D(M)` is the shear by `M_f - M_f*` for the finite adelic
frames. -/
@[simp]
theorem adelicCenter_snd (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    (D.adelicCenter M : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 =
      D.finiteSplitting.shear (M.2 - M.2ᴴ) (by simp [neg_sub]) :=
  (rfl)

/-- The elements `z_D(M)` fix the frame `k`, so they fix `e k` for every adele `e`. -/
@[simp]
theorem adelicCenter_mem_frameStabilizer (e : 𝔸[E])
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicCenter M ∈ D.frameStabilizer e :=
  D.mem_frameStabilizer_of_mul_k (by rw [adelicCenter_fst, shear_mul_k])
    (by rw [adelicCenter_snd, shear_mul_k]) e

/-- **Conjugating the centre.** If `g ∈ G(V)` acts on the adelic frame `k` by `a`, that is
`g k = k a` at the infinite and at the finite places, then `g z_D(M) g⁻¹ = z_D(a M a*)`. -/
theorem mul_adelicCenter_of_mul_k {g : adelicUnitaryGroup E s}
    {a : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]}
    (h₁ : ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n (InfiniteAdeleRing E)) *
      D.infiniteSplitting.k = D.infiniteSplitting.k * a.1)
    (h₂ : ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * a.2)
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    g * D.adelicCenter M = D.adelicCenter (a.1 * M.1 * a.1ᴴ, a.2 * M.2 * a.2ᴴ) * g := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · have h := D.infiniteSplitting.mul_shear_of_mul_k (g := adelicUnitaryGroup.infinitePart E s g)
      (by rwa [adelicUnitaryGroup.coe_infinitePart]) (X := M.1 - M.1ᴴ) (by simp)
    simpa only [Subgroup.coe_mul, Prod.fst_mul, adelicCenter_fst, Matrix.mul_sub,
      Matrix.sub_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      adelicUnitaryGroup.coe_infinitePart] using congrArg Subtype.val h
  · have h := D.finiteSplitting.mul_shear_of_mul_k
      (g := MulEquiv.subgroupCongr unitaryGroupOf_one.symm (adelicUnitaryGroup.finitePart E s g))
      (by rwa [MulEquiv.subgroupCongr_apply, adelicUnitaryGroup.coe_finitePart])
      (X := M.2 - M.2ᴴ) (by simp)
    simpa only [Subgroup.coe_mul, Prod.snd_mul, adelicCenter_snd, Matrix.mul_sub,
      Matrix.sub_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      adelicUnitaryGroup.coe_finitePart, MulEquiv.subgroupCongr_apply] using congrArg Subtype.val h

/-- An element fixing the adelic frame `k` commutes with every `z_D(M)`. -/
theorem commute_adelicCenter_of_mem_frameStabilizer {g : adelicUnitaryGroup E s}
    (hg : g ∈ D.frameStabilizer 1) (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    Commute (D.adelicCenter M) g := by
  rw [mem_frameStabilizer_iff, Prod.fst_one, Prod.snd_one, one_smul, one_smul] at hg
  have h := D.mul_adelicCenter_of_mul_k (a := 1) (by rw [hg.1, Prod.fst_one, Matrix.mul_one])
    (by rw [hg.2, Prod.snd_one, Matrix.mul_one]) M
  simp only [Prod.fst_one, Prod.snd_one, Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h
  exact h.symm

/-- `z_D(0)` is the identity. -/
@[simp]
theorem adelicCenter_zero : D.adelicCenter 0 = 1 := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;> simp

/-- `z_D(M) = 1` for hermitian `M`: in each component `z_D(M)` is the shear by `M - M* = 0`. -/
theorem adelicCenter_eq_one_of_isHermitian
    {M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]} (h₁ : M.1.IsHermitian)
    (h₂ : M.2.IsHermitian) : D.adelicCenter M = 1 := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;> simp [h₁.eq, h₂.eq]

/-- `z_D` is additive: `z_D(M + N) = z_D(M) z_D(N)`, componentwise the group law of the
shears. -/
theorem adelicCenter_add (M N : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicCenter (M + N) = D.adelicCenter M * D.adelicCenter N := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [Subgroup.coe_mul, Prod.fst_mul, adelicCenter_fst, adelicCenter_fst, adelicCenter_fst,
      ← Subgroup.coe_mul, shear_mul_shear]
    congr 2
    simp only [Prod.fst_add, conjTranspose_add]
    abel
  · rw [Subgroup.coe_mul, Prod.snd_mul, adelicCenter_snd, adelicCenter_snd, adelicCenter_snd,
      ← Subgroup.coe_mul, shear_mul_shear]
    congr 2
    simp only [Prod.snd_add, conjTranspose_add]
    abel

/-- The central element `z_D(M)`, the shear by `M - M*`, is the unipotent element `n(0, -2 j M)`
for `j ∈ Eˣ` with `j* = -j`: only the hermitian part of the second parameter of `n`
matters. -/
theorem adelicCenter_eq_adelicUnipotent_smul
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicCenter M = D.adelicUnipotent hj 0
      (algebraMap E (InfiniteAdeleRing E) (-(2 * j)) • M.1,
        algebraMap E 𝔸ᶠ[E] (-(2 * j)) • M.2) := by
  have hc : D.adelicCenter M = D.adelicUnipotent hj 0
      (-(algebraMap E (InfiniteAdeleRing E) j • (M.1 - M.1ᴴ)),
        -(algebraMap E 𝔸ᶠ[E] j • (M.2 - M.2ᴴ))) := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [adelicCenter_fst, adelicUnipotent_fst,
        shear_eq_unipotent _ (Units.star_coe_map_eq_neg algebraMap_star_comm hj)]
      simp only [Units.coe_map, MonoidHom.coe_ofClass, Prod.fst_zero]
    · rw [adelicCenter_snd, adelicUnipotent_snd,
        shear_eq_unipotent _ (Units.star_coe_map_eq_neg algebraMap_star_comm hj)]
      simp only [Units.coe_map, MonoidHom.coe_ofClass, Prod.snd_zero]
  rw [hc, adelicUnipotent_eq_adelicUnipotent_iff]
  refine ⟨rfl, ?_, ?_⟩ <;>
    simp only [conjTranspose_smul, conjTranspose_neg, conjTranspose_sub,
      conjTranspose_conjTranspose, ← algebraMap_star_comm, star_neg, star_mul, hj, star_ofNat,
      map_neg, map_mul, map_ofNat] <;>
    module

/-! ### Line shifts -/

/-- The **line shift** `n_u(a)` along a column `u` of the core `V₀`, for an adelic row
`a ∈ M_{1 × p}(𝔸)`: the adelic unipotent element `n(x₀⁻¹ u a, 0)` with core displacement `u a`,
read in the adelic frame `x₀` of `V₀`. -/
def adelicLineShift (u : Matrix n₀ Unit E)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) : adelicUnitaryGroup E s :=
  D.adelicUnipotent hj
    ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _) * a.1,
      (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) * a.2) 0

/-- The definition of the line shift `n_u(a) = n(x₀⁻¹ u a, 0)`. -/
theorem adelicLineShift_def (u : Matrix n₀ Unit E)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.adelicLineShift hj u a = D.adelicUnipotent hj
      ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _) * a.1,
        (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) * a.2) 0 :=
  (rfl)

/-- The line shift by the zero row is the identity. -/
@[simp]
theorem adelicLineShift_zero (u : Matrix n₀ Unit E) : D.adelicLineShift hj u 0 = 1 := by
  simp [adelicLineShift_def, ← Prod.zero_eq_mk]

/-- The line shift by a row over `E` is a rational point. -/
theorem adelicLineShift_mem_rationalPoints (u : Matrix n₀ Unit E) (r : Matrix Unit p E) :
    D.adelicLineShift hj u (r.map (algebraMap E _), r.map (algebraMap E _)) ∈
      V.rationalPoints := by
  have h := D.adelicUnipotent_mem_rationalPoints hj (u * r) 0
  simp only [Matrix.map_mul, Matrix.map_zero _ (map_zero _), ← Matrix.mul_assoc] at h
  simpa [adelicLineShift_def, ← Prod.zero_eq_mk] using h

/-- The finite component of a line shift fixes the finite adelic frame of `D`. -/
theorem finitePart_adelicLineShift_mul_k (u : Matrix n₀ Unit E)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    ((adelicUnitaryGroup.finitePart E s (D.adelicLineShift hj u a) : GL n 𝔸ᶠ[E]) :
      Matrix n n 𝔸ᶠ[E]) * D.finiteSplitting.k = D.finiteSplitting.k := by
  rw [adelicUnitaryGroup.coe_finitePart, adelicLineShift_def, adelicUnipotent_snd,
    unipotent_mul_k]

/-- A line shift does not change how a point acts on the finite adelic frame of `D`: if
`g_f k = k c`, then `(n_u(a) g)_f k = k c`. -/
theorem finitePart_adelicLineShift_mul_mul_k (u : Matrix n₀ Unit E)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) {g : adelicUnitaryGroup E s}
    {c : Matrix p p 𝔸ᶠ[E]}
    (hg : ((adelicUnitaryGroup.finitePart E s g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * c) :
    ((adelicUnitaryGroup.finitePart E s (D.adelicLineShift hj u a * g) : GL n 𝔸ᶠ[E]) :
      Matrix n n 𝔸ᶠ[E]) * D.finiteSplitting.k = D.finiteSplitting.k * c := by
  rw [map_mul, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, hg, ← Matrix.mul_assoc,
    D.finitePart_adelicLineShift_mul_k hj u a]

/-! ### The centre and the line shifts, together -/

/-- `z_D(M)` is the adelic unipotent element `n(0, -j (M - M*))`. -/
theorem adelicCenter_eq_adelicUnipotent
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicCenter M = D.adelicUnipotent hj 0
      (-(algebraMap E (InfiniteAdeleRing E) j • (M.1 - M.1ᴴ)),
        -(algebraMap E 𝔸ᶠ[E] j • (M.2 - M.2ᴴ))) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [adelicCenter_fst, adelicUnipotent_fst,
      shear_eq_unipotent _ (Units.star_coe_map_eq_neg algebraMap_star_comm hj)]
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Prod.fst_zero]
  · rw [adelicCenter_snd, adelicUnipotent_snd,
      shear_eq_unipotent _ (Units.star_coe_map_eq_neg algebraMap_star_comm hj)]
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Prod.snd_zero]

/-- `z_D(M)` commutes with every adelic unipotent element `n(c, b)`. -/
theorem commute_adelicCenter_adelicUnipotent
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
    (b : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    Commute (D.adelicCenter M) (D.adelicUnipotent hj c b) :=
  D.commute_adelicCenter_of_mem_frameStabilizer (D.adelicUnipotent_mem_frameStabilizer hj 1 c b) M

/-- `z_D(M)` is a rational point when `M` is a matrix over `E`. -/
theorem adelicCenter_mem_rationalPoints (q : Matrix p p E) :
    D.adelicCenter (q.map (algebraMap E _), q.map (algebraMap E _)) ∈ V.rationalPoints := by
  -- write `z_D` as a unipotent element, with a purely imaginary unit, which every CM field has
  obtain ⟨j, hj⟩ := exists_unit_star_eq_neg (TauCeti.NumberField.IsCMField.exists_star_ne_self E)
  have h := D.adelicUnipotent_mem_rationalPoints hj 0 (-((j : E) • (q - qᴴ)))
  rw [D.adelicCenter_eq_adelicUnipotent hj]
  convert h using 2
  · simp only [Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Prod.zero_eq_mk]
  · ext : 1 <;> ext i k <;>
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply,
        conjTranspose_apply] <;>
      simp

/-- The line shift `n_u(a)` is, at the infinite places, the line shift along the column
`x₀⁻¹ u` of the archimedean adelic frames. -/
private theorem adelicLineShift_fst (u : Matrix n₀ Unit E)
    (hu : ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _) :
        Matrix n₀ Unit (InfiniteAdeleRing E))ᴴ *
      diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
      ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _)) =
        (0 : Matrix Unit Unit (InfiniteAdeleRing E)))
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    (D.adelicLineShift hj u a : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 =
      D.infiniteSplitting.lineShift (Units.star_coe_map_eq_neg algebraMap_star_comm hj) hu
        (Multiplicative.ofAdd a.1) := by
  rw [adelicLineShift_def, adelicUnipotent_fst, lineShift_apply, Prod.fst_zero]

/-- The line shift `n_u(a)` is, at the finite places, the line shift along the column `x₀⁻¹ u` of
the finite adelic frames. -/
private theorem adelicLineShift_snd (u : Matrix n₀ Unit E)
    (hu : ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) :
        Matrix n₀ Unit 𝔸ᶠ[E])ᴴ * 1 *
      ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _)) =
        (0 : Matrix Unit Unit 𝔸ᶠ[E]))
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    (D.adelicLineShift hj u a : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 =
      D.finiteSplitting.lineShift (Units.star_coe_map_eq_neg algebraMap_star_comm hj) hu
        (Multiplicative.ofAdd a.2) := by
  rw [adelicLineShift_def, adelicUnipotent_snd, lineShift_apply, Prod.snd_zero]

private theorem conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero {u v : Matrix n₀ Unit E}
    (h : uᴴ * V₀.gram * v = 0) :
    ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _) :
        Matrix n₀ Unit (InfiniteAdeleRing E))ᴴ *
      diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
      ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * v.map (algebraMap E _)) =
        (0 : Matrix Unit Unit (InfiniteAdeleRing E)) := by
  rw [V₀.conjTranspose_inv_mul_mul_of_star_mul V₀.star_mul_gram_mul_fst, h,
    Matrix.map_zero _ (map_zero _)]

private theorem conjTranspose_inv_frame_snd_mul_eq_zero {u v : Matrix n₀ Unit E}
    (h : uᴴ * V₀.gram * v = 0) :
    ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) : Matrix n₀ Unit 𝔸ᶠ[E])ᴴ *
      (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) *
      ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * v.map (algebraMap E _)) =
        (0 : Matrix Unit Unit 𝔸ᶠ[E]) := by
  rw [V₀.conjTranspose_inv_mul_mul_of_star_mul V₀.star_mul_gram_mul_snd, h,
    Matrix.map_zero _ (map_zero _)]

variable {u v : Matrix n₀ Unit E}

/-- The line shift along an isotropic column `u` is additive: `n_u(a + a') = n_u(a) n_u(a')`. -/
theorem adelicLineShift_add (hu : uᴴ * V₀.gram * u = 0)
    (a a' : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.adelicLineShift hj u (a + a') = D.adelicLineShift hj u a * D.adelicLineShift hj u a' := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp only [Subgroup.coe_mul, Prod.fst_mul,
      D.adelicLineShift_fst hj u (conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero hu),
      Prod.fst_add, ofAdd_add, map_mul]
  · simp only [Subgroup.coe_mul, Prod.snd_mul,
      D.adelicLineShift_snd hj u (conjTranspose_inv_frame_snd_mul_eq_zero hu),
      Prod.snd_add, ofAdd_add, map_mul]

/-- **Exchange of two line shifts.** For isotropic columns `u` and `v` of the core with
`u* J₀ v = 1` and adelic rows `a`, `b`, `n_v(b) n_u(a) = z_D(a* b) n_u(a) n_v(b)`. -/
theorem adelicLineShift_mul_adelicLineShift_eq_adelicCenter_mul (hu : uᴴ * V₀.gram * u = 0)
    (hv : vᴴ * V₀.gram * v = 0) (huv : uᴴ * V₀.gram * v = 1)
    (a b : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.adelicLineShift hj v b * D.adelicLineShift hj u a =
      D.adelicCenter (a.1ᴴ * b.1, a.2ᴴ * b.2) *
        (D.adelicLineShift hj u a * D.adelicLineShift hj v b) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · have huv' := V₀.conjTranspose_inv_mul_mul_of_star_mul V₀.star_mul_gram_mul_fst u v
    rw [huv, Matrix.map_one _ (map_zero _) (map_one _)] at huv'
    have h := D.infiniteSplitting.lineShift_mul_lineShift_eq_shear_mul
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj)
      (conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero hu)
      (conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero hv) huv' a.1 b.1
    simp only [Subgroup.coe_mul, Prod.fst_mul, adelicCenter_fst,
      D.adelicLineShift_fst hj u (conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero hu),
      D.adelicLineShift_fst hj v (conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero hv),
      conjTranspose_mul, conjTranspose_conjTranspose]
    exact congrArg Subtype.val h
  · have huv' := V₀.conjTranspose_inv_mul_mul_of_star_mul V₀.star_mul_gram_mul_snd u v
    rw [huv, Matrix.map_one _ (map_zero _) (map_one _)] at huv'
    have h := D.finiteSplitting.lineShift_mul_lineShift_eq_shear_mul
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj)
      (conjTranspose_inv_frame_snd_mul_eq_zero hu)
      (conjTranspose_inv_frame_snd_mul_eq_zero hv) huv' a.2 b.2
    simp only [Subgroup.coe_mul, Prod.snd_mul, adelicCenter_snd,
      D.adelicLineShift_snd hj u (conjTranspose_inv_frame_snd_mul_eq_zero hu),
      D.adelicLineShift_snd hj v (conjTranspose_inv_frame_snd_mul_eq_zero hv),
      conjTranspose_mul, conjTranspose_conjTranspose]
    exact congrArg Subtype.val h

/-- **Conjugating the finite centre.** If the finite component of `g ∈ G(s)` acts on the finite
adelic frame `x_f⁻¹ k` of `D` by `c`, then `g z_D(0, N) g⁻¹ = z_D(0, c N c*)`. -/
theorem mul_adelicCenter_zero_of_mul_k {g : adelicUnitaryGroup E s} {c : Matrix p p 𝔸ᶠ[E]}
    (hg : ((adelicUnitaryGroup.finitePart E s g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * c) (N : Matrix p p 𝔸ᶠ[E]) :
    g * D.adelicCenter (0, N) = D.adelicCenter (0, c * N * cᴴ) * g := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp
  · have h := D.finiteSplitting.mul_shear_of_mul_k
      (g := MulEquiv.subgroupCongr unitaryGroupOf_one.symm (adelicUnitaryGroup.finitePart E s g))
      (a := c) (by rw [MulEquiv.subgroupCongr_apply]; exact hg) (X := N - Nᴴ) (by simp)
    simpa only [Subgroup.coe_mul, Prod.snd_mul, adelicCenter_snd, Matrix.mul_sub,
      Matrix.sub_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      adelicUnitaryGroup.coe_finitePart, MulEquiv.subgroupCongr_apply] using congrArg Subtype.val h

/-! ### Rational points and larger frames -/

/-- **Conjugating the centre by a rational point.** If a rational point `γ` acts on the frame `k`
by `a`, that is `γ k = k a`, then `γ z_D(M) γ⁻¹ = z_D(a M a*)`. -/
theorem rationalEmbedding_mul_adelicCenter {γ : unitaryGroupOf V.gram} {a : Matrix p p E}
    (hγ : ((γ : GL n E) : Matrix n n E) * D.k = D.k * a)
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    V.rationalEmbedding γ * D.adelicCenter M =
      D.adelicCenter (a.map (algebraMap E _) * M.1 * (a.map (algebraMap E _))ᴴ,
        a.map (algebraMap E _) * M.2 * (a.map (algebraMap E _))ᴴ) * V.rationalEmbedding γ := by
  refine D.mul_adelicCenter_of_mul_k
    (a := (a.map (algebraMap E (InfiniteAdeleRing E)), a.map (algebraMap E 𝔸ᶠ[E]))) ?_ ?_ M
  · rw [← adelicUnitaryGroup.coe_infinitePart, FramedHermitianSpace.infinitePart_rationalEmbedding,
      FramedHermitianSpace.coe_infiniteRationalEmbedding, infiniteSplitting_k]
    simp only [Units.val_mul, coe_units_inv, GeneralLinearGroup.val_map_apply,
      Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnits_det_units V.frame.1),
      ← Matrix.map_mul, hγ]
  · rw [← adelicUnitaryGroup.coe_finitePart, FramedHermitianSpace.finitePart_rationalEmbedding,
      FramedHermitianSpace.coe_finiteRationalEmbedding, finiteSplitting_k]
    simp only [Units.val_mul, coe_units_inv, GeneralLinearGroup.val_map_apply,
      Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnits_det_units V.frame.2),
      ← Matrix.map_mul, hγ]

variable {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {V₁ : FramedHermitianSpace E s₁} {V₂ : FramedHermitianSpace E s₂}

/-- If the frame of a splitting `C` of the same space is `(k_A, k)` for a splitting `A`, then so
is its finite adelic frame. -/
theorem finiteSplitting_k_eq_fromCols {A : IsotropicSplitting V.gram V₁.gram Unit}
    {C : IsotropicSplitting V.gram V₂.gram (Unit ⊕ p)} (hC : C.k = fromCols A.k D.k) :
    C.finiteSplitting.k = fromCols A.finiteSplitting.k D.finiteSplitting.k := by
  rw [finiteSplitting_k C, finiteSplitting_k A, finiteSplitting_k D, hC, Matrix.fromCols_map,
    Matrix.mul_fromCols]

/-- If `ι u` is the frame of a splitting `A` of the same space and `v* J₀ u = 1`, then the finite
component of the line shift `n_v(a)` sends the finite adelic frame `k_A` to `k_A + k a_f*`. -/
theorem finitePart_adelicLineShift_mul_k_of_k_eq {u v : Matrix n₀ Unit E}
    {A : IsotropicSplitting V.gram V₁.gram Unit} (hA : A.k = D.ι * u)
    (hvu : vᴴ * V₀.gram * u = 1) (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    ((adelicUnitaryGroup.finitePart E s (D.adelicLineShift hj v a) : GL n 𝔸ᶠ[E]) :
      Matrix n n 𝔸ᶠ[E]) * A.finiteSplitting.k =
        A.finiteSplitting.k + D.finiteSplitting.k * a.2ᴴ := by
  have hk : A.finiteSplitting.k = D.finiteSplitting.ι *
      ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _)) := by
    simp [hA, Matrix.mul_assoc, Matrix.map_mul]
  have h := V₀.conjTranspose_inv_mul_mul_of_star_mul V₀.star_mul_gram_mul_snd v u
  rw [hvu, Matrix.map_one _ (map_zero _) (map_one _)] at h
  rw [adelicUnitaryGroup.coe_finitePart, adelicLineShift_def, adelicUnipotent_snd, hk,
    ← Matrix.mul_assoc, unipotent_mul_ι, Matrix.add_mul, conjTranspose_mul _ a.2]
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h, Matrix.mul_one]

/-- If `ι u` and `(k_A, k)` are the frames of splittings `A` and `C` of the same space,
`v* J₀ u = 1`, and `Z` acts on the finite adelic frames `k_A` and `k` by `α` and `γ`, then
`n_v(a) Z` acts on the finite adelic frame `(k_A, k)` of `C` by the block lower triangular matrix
with diagonal blocks `α`, `γ` and lower block `a_f* α`. -/
theorem finitePart_adelicLineShift_mul_mul_k_eq_k_mul_fromBlocks {u v : Matrix n₀ Unit E}
    {A : IsotropicSplitting V.gram V₁.gram Unit} {C : IsotropicSplitting V.gram V₂.gram (Unit ⊕ p)}
    (hA : A.k = D.ι * u) (hC : C.k = fromCols A.k D.k) (hvu : vᴴ * V₀.gram * u = 1)
    {Z : adelicUnitaryGroup E s} {α : Matrix Unit Unit 𝔸ᶠ[E]} {γ : Matrix p p 𝔸ᶠ[E]}
    (hα : ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      A.finiteSplitting.k = A.finiteSplitting.k * α)
    (hγ : ((adelicUnitaryGroup.finitePart E s Z : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *
      D.finiteSplitting.k = D.finiteSplitting.k * γ)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    ((adelicUnitaryGroup.finitePart E s (D.adelicLineShift hj v a * Z) : GL n 𝔸ᶠ[E]) :
      Matrix n n 𝔸ᶠ[E]) * C.finiteSplitting.k =
        C.finiteSplitting.k * fromBlocks α 0 (a.2ᴴ * α) γ := by
  rw [D.finiteSplitting_k_eq_fromCols hC, mul_fromCols, fromCols_mul_fromBlocks, map_mul,
    Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc, hα, hγ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.finitePart_adelicLineShift_mul_k_of_k_eq hj hA hvu,
    D.finitePart_adelicLineShift_mul_k hj, Matrix.mul_zero, zero_add, Matrix.add_mul,
    Matrix.mul_assoc]

/-- If the frame of a splitting `D₁` of the same space is orthogonal to the frame `k` of `D`, then
the elements `z_{D₁}(M)` fix `k`, so they fix `e k` for every adele `e`. -/
theorem adelicCenter_mem_frameStabilizer_of_lCoord_mul_k {q : Type*} [Fintype q] [DecidableEq q]
    {D₁ : IsotropicSplitting V.gram V₁.gram q} (h : D₁.lCoord * D.k = 0) (e : 𝔸[E])
    (M : Matrix q q (InfiniteAdeleRing E) × Matrix q q 𝔸ᶠ[E]) :
    D₁.adelicCenter M ∈ D.frameStabilizer e := by
  refine D.mem_frameStabilizer_of_mul_k ?_ ?_ e
  · rw [adelicCenter_fst]
    refine shear_mul_of_lCoord_mul_eq_zero _ _ _ ?_
    rw [infiniteSplitting_lCoord, infiniteSplitting_k]
    simp [Matrix.mul_assoc, ← Matrix.map_mul, h]
  · rw [adelicCenter_snd]
    refine shear_mul_of_lCoord_mul_eq_zero _ _ _ ?_
    rw [finiteSplitting_lCoord, finiteSplitting_k]
    simp [Matrix.mul_assoc, ← Matrix.map_mul, h]

/-- If `ι u` is the frame of a splitting `A` of the same space, then the line shifts `n_u(a)` of `D`
fix it, so they fix its multiple by every adele `e`. -/
theorem adelicLineShift_mem_frameStabilizer {u : Matrix n₀ Unit E}
    {A : IsotropicSplitting V.gram V₁.gram Unit} (hA : A.k = D.ι * u) (e : 𝔸[E])
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.adelicLineShift hj u a ∈ A.frameStabilizer e := by
  have hu := D.conjTranspose_mul_core_mul_eq_zero_of_k_eq hA
  refine A.mem_frameStabilizer_of_mul_k ?_ ?_ e
  · have hk : A.infiniteSplitting.k = D.infiniteSplitting.ι *
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _)) := by
      simp [hA, Matrix.mul_assoc, Matrix.map_mul]
    rw [D.adelicLineShift_fst hj u (conjTranspose_inv_frame_fst_mul_diagonal_mul_eq_zero hu), hk,
      lineShift_mul_ι_mul]
  · have hk : A.finiteSplitting.k = D.finiteSplitting.ι *
        ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _)) := by
      simp [hA, Matrix.mul_assoc, Matrix.map_mul]
    rw [D.adelicLineShift_snd hj u (conjTranspose_inv_frame_snd_mul_eq_zero hu), hk,
      lineShift_mul_ι_mul]

/-- **The centre along a frame with one more column.** Let `u` be a column of the core of `D`, and
let `A` and `C` be splittings of the same space with frames `ι u` and `(ι u, k)`. Then
`z_C(M) = z_D(M₂₂) n_u(M₂₁* - M₁₂) z_A(M₁₁)`, where `M₁₁`, `M₁₂`, `M₂₁`, `M₂₂` are the blocks
of `M`. -/
theorem adelicCenter_eq_mul_adelicLineShift_mul {u : Matrix n₀ Unit E}
    {A : IsotropicSplitting V.gram V₁.gram Unit} {C : IsotropicSplitting V.gram V₂.gram (Unit ⊕ p)}
    (hA : A.k = D.ι * u) (hC : C.k = fromCols (D.ι * u) D.k)
    (M : Matrix (Unit ⊕ p) (Unit ⊕ p) (InfiniteAdeleRing E) × Matrix (Unit ⊕ p) (Unit ⊕ p) 𝔸ᶠ[E]) :
    C.adelicCenter M = D.adelicCenter (M.1.toBlocks₂₂, M.2.toBlocks₂₂) *
      D.adelicLineShift hj u (M.1.toBlocks₂₁ᴴ - M.1.toBlocks₁₂, M.2.toBlocks₂₁ᴴ - M.2.toBlocks₁₂) *
        A.adelicCenter (M.1.toBlocks₁₁, M.2.toBlocks₁₁) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · have h := D.infiniteSplitting.shear_fromBlocks
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj)
      (u := (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _))
      (D₁ := A.infiniteSplitting) (C := C.infiniteSplitting)
      (by simp [hA, Matrix.mul_assoc, Matrix.map_mul])
      (by simp [hC, Matrix.mul_assoc, Matrix.map_mul, mul_fromCols, fromCols_map])
      (x := M.1.toBlocks₁₁ - M.1.toBlocks₁₁ᴴ) (by simp) (M.1.toBlocks₂₁ᴴ - M.1.toBlocks₁₂)
      (y := M.1.toBlocks₂₂ - M.1.toBlocks₂₂ᴴ) (by simp)
    simpa only [Subgroup.coe_mul, Prod.fst_mul, adelicCenter_fst, adelicLineShift_def,
      adelicUnipotent_fst, Prod.fst_zero, ← sub_conjTranspose_eq_fromBlocks] using
      congrArg Subtype.val h
  · have h := D.finiteSplitting.shear_fromBlocks
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj)
      (u := (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _))
      (D₁ := A.finiteSplitting) (C := C.finiteSplitting)
      (by simp [hA, Matrix.mul_assoc, Matrix.map_mul])
      (by simp [hC, Matrix.mul_assoc, Matrix.map_mul, mul_fromCols, fromCols_map])
      (x := M.2.toBlocks₁₁ - M.2.toBlocks₁₁ᴴ) (by simp) (M.2.toBlocks₂₁ᴴ - M.2.toBlocks₁₂)
      (y := M.2.toBlocks₂₂ - M.2.toBlocks₂₂ᴴ) (by simp)
    simpa only [Subgroup.coe_mul, Prod.snd_mul, adelicCenter_snd, adelicLineShift_def,
      adelicUnipotent_snd, Prod.snd_zero, ← sub_conjTranspose_eq_fromBlocks] using
      congrArg Subtype.val h

end IsotropicSplitting

end TauCeti
