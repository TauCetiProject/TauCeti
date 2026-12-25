/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Bessel.Basic
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Transport of the Bessel data along similitudes of framed pairs

Let `f` be a frame of a relevant pair `i : W → V` and `f'` a frame of a relevant pair
`i' : W' → V'`, both of codimension `2 r + 1`, and let `φ : W ≅ W'` and `ψ : V ≅ V'` be linear
equivalences with `ψ ∘ i = i' ∘ φ`. If `ψ` scales the ambient form by a unit `c`, then `φ`
scales the smaller form by the same unit.
For `c = 1` these are isometries, as in the frame transport `RelevantFrame.map`.
Conjugation by `ψ` and by `φ` identifies `U(V)` with `U(V')` and `U(W)` with
`U(W')`. This file shows that it carries the Bessel data of `f` to those of `f'`:

* if `ψ` carries the isotropic vectors `xₖ` of `f` to those of `f'`, it carries the unipotent group
  `N`, the Bessel subgroup `H = N ⋊ U(W)` and its embedding in `U(V) × U(W)` to those of `f'`
  (the embedding of `U(W)` in `U(V)` only depends on `i`);
* if moreover `ψ` carries the line vector `e` of `f` to that of `f'`, it carries the Bessel
  coordinate `b` and the Bessel character `ν` to those of `f'`. The dual vectors `yₖ` play no
  role.

The transports respect identities, inverses and composites.

Taking `W' = W`, `V' = V` and `φ = 1`, this says that frames of one relevant pair related by an
element `g` of `U(V)` fixing `i W` pointwise have Bessel subgroups conjugate by `(g, 1)`, with
corresponding characters. Such a `g` exists exactly when the line vectors of the two frames have
the same norm (`TauCeti.SignedHermitianSpace.RelevantFrame.isometryEquivOfFormEq`): changing the
hyperbolic frame, or the line vector within its norm class, changes the Bessel data only by a
conjugation.

## Main definitions

* `TauCeti.SignedHermitianSpace.RelevantFrame.besselUnipotentCongr`: the isomorphism `N ≃* N'`,
  `n ↦ ψ n ψ⁻¹`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselSubgroupCongr`: the isomorphism
  `N ⋊ U(W) ≃* N' ⋊ U(W')`, `(n, g) ↦ (ψ n ψ⁻¹, φ g φ⁻¹)`.

## Main statements

* `TauCeti.SignedHermitianSpace.RelevantFrame.flagStabilizer_eq_map`: conjugation by `ψ` carries
  the flag parabolic onto the corresponding parabolic.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselUnipotent_eq_map`: conjugation by `ψ` carries
  `N` onto `N'`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselCoordinate_besselUnipotentCongr`: the
  coordinates correspond, `b'(ψ n ψ⁻¹) = b(n)`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.unitaryEmbedding_isometryGroupCongrOfSMul`: the
  embeddings of the unitary groups of the smaller spaces correspond.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselEmbedding_besselSubgroupCongr`,
  `TauCeti.SignedHermitianSpace.RelevantFrame.range_besselEmbedding_eq_map`: the embeddings of the
  Bessel subgroups in `U(V) × U(W)` and `U(V') × U(W')` correspond, and conjugation carries the
  image of the one onto the image of the other.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselCharacter_besselSubgroupCongr`: the Bessel
  characters correspond, `ν' ∘ transport = ν`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.range_besselEmbedding_eq_map_conj`: on a fixed
  pair, a change of frame by `g ∈ U(V)` fixing `i W` conjugates the embedded Bessel subgroup by
  `(g, 1)`.
* `TauCeti.SignedHermitianSpace.RelevantFrame.besselSubgroupCongr_refl`,
  `TauCeti.SignedHermitianSpace.RelevantFrame.besselSubgroupCongr_symm`,
  `TauCeti.SignedHermitianSpace.RelevantFrame.besselSubgroupCongr_trans`: identity, inverse and
  composition laws.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), 1–109, §12.
-/

public section

open Module

namespace TauCeti

namespace SignedHermitianSpace

namespace RelevantFrame

variable {K W V W' V' W'' V'' : Type*} [CommRing K] {σ : K →+* K}
  [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
  [AddCommGroup W'] [Module K W'] [AddCommGroup V'] [Module K V']
  [AddCommGroup W''] [Module K W''] [AddCommGroup V''] [Module K V'']
  {HW : SignedHermitianSpace K W σ 1} {HV : SignedHermitianSpace K V σ 1}
  {HW' : SignedHermitianSpace K W' σ 1} {HV' : SignedHermitianSpace K V' σ 1}
  {HW'' : SignedHermitianSpace K W'' σ 1} {HV'' : SignedHermitianSpace K V'' σ 1}
  {i : W →ₗ[K] V} {i' : W' →ₗ[K] V'} {i'' : W'' →ₗ[K] V''} {r : ℕ}
  (f : RelevantFrame HW HV i r) (f' : RelevantFrame HW' HV' i' r)
  (f'' : RelevantFrame HW'' HV'' i'' r)

/-! ### Transport of the Bessel unipotent group and its coordinate -/

section Unipotent

variable (ψ : V ≃ₗ[K] V') (c : Kˣ) (hψ : ∀ x y, HV'.form (ψ x) (ψ y) = c * HV.form x y)
  (ψ' : V' ≃ₗ[K] V'') (d : Kˣ) (hψ' : ∀ x y, HV''.form (ψ' x) (ψ' y) = d * HV'.form x y)

private theorem mem_spanFlag_iff_symm_mem (hx : ∀ k, ψ (f.x k) = f'.x k) (j : ℕ) (z : V') :
    z ∈ spanFlag K f'.x j ↔ ψ.symm z ∈ spanFlag K f.x j := by
  have h : spanFlag K f'.x j = (spanFlag K f.x j).map ψ.toLinearMap := by
    rw [map_spanFlag]
    exact congrArg (spanFlag K · j) (funext fun k ↦ (hx k).symm)
  rw [h, Submodule.mem_map_equiv]

/-- A similitude carrying the isotropic vectors to their counterparts transports the
stabilizer of the entire flag. -/
theorem flagStabilizer_eq_map (hx : ∀ k, ψ (f.x k) = f'.x k) :
    f'.flagStabilizer = f.flagStabilizer.map (ψ.isometryGroupCongrOfSMul c hψ).toMonoidHom := by
  ext g
  rw [Subgroup.mem_map_equiv, mem_flagStabilizer_iff, mem_flagStabilizer_iff]
  refine forall_congr' fun j ↦ ?_
  -- Test the two flag equalities at g z and a x, where a = ψ⁻¹ g ψ. Reindexing z as ψ x
  -- then identifies both membership tests since ψ carries each flag step to its counterpart.
  let a := ((ψ.isometryGroupCongrOfSMul c hψ).symm g).val
  rw [Submodule.ext_iff, Submodule.ext_iff, g.val.surjective.forall, a.surjective.forall]
  simp only [Submodule.mem_map_equiv, a, LinearEquiv.symm_apply_apply]
  rw [ψ.surjective.forall]
  simp only [f.mem_spanFlag_iff_symm_mem f' ψ hx, LinearEquiv.symm_apply_apply,
    LinearEquiv.coe_isometryGroupCongrOfSMul_symm_apply]

/-- **Transport of `N`.** A similitude `ψ : V ≅ V'` carrying the isotropic vectors
`xₖ` of a frame `f` to those of a frame `f'` conjugates the Bessel unipotent group of `f` onto
that of `f'`. -/
theorem besselUnipotent_eq_map (hx : ∀ k, ψ (f.x k) = f'.x k) :
    f'.besselUnipotent = f.besselUnipotent.map (ψ.isometryGroupCongrOfSMul c hψ).toMonoidHom := by
  ext n
  rw [Subgroup.mem_map_equiv, mem_besselUnipotent_iff, mem_besselUnipotent_iff]
  simp only [f.mem_spanFlag_iff_symm_mem f' ψ hx, map_sub,
    LinearEquiv.coe_isometryGroupCongrOfSMul_symm_apply, ← hx,
    LinearEquiv.symm_apply_apply]
  refine and_congr Iff.rfl ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · simpa using h (ψ v) fun k ↦ by rw [hψ, hv, mul_zero]
  · simpa using h (ψ.symm v) fun k ↦ by
      apply c.isUnit.mul_right_inj.mp
      rw [← hψ, ψ.apply_symm_apply, hv, mul_zero]

/-- **The transport of `N`**: conjugation by a similitude `ψ : V ≅ V'` carrying the
isotropic vectors `xₖ` of `f` to those of `f'` is an isomorphism `n ↦ ψ n ψ⁻¹` from the Bessel
unipotent group of `f` to that of `f'`. -/
def besselUnipotentCongr (hx : ∀ k, ψ (f.x k) = f'.x k) :
    f.besselUnipotent ≃* f'.besselUnipotent :=
  Subgroup.congrOfMapEq (ψ.isometryGroupCongrOfSMul c hψ)
    (f.besselUnipotent_eq_map f' ψ c hψ hx).symm

/-- The transport of `N` is conjugation by `ψ`. -/
@[simp]
theorem coe_besselUnipotentCongr_apply (hx : ∀ k, ψ (f.x k) = f'.x k) (n : f.besselUnipotent) :
    (f.besselUnipotentCongr f' ψ c hψ hx n : HV'.form.isometryGroup) =
      ψ.isometryGroupCongrOfSMul c hψ n :=
  Subgroup.coe_congrOfMapEq_apply _ _ n

/-- The inverse of the transport of `N` is conjugation by `ψ⁻¹`. -/
@[simp]
theorem coe_besselUnipotentCongr_symm_apply (hx : ∀ k, ψ (f.x k) = f'.x k)
    (n : f'.besselUnipotent) :
    ((f.besselUnipotentCongr f' ψ c hψ hx).symm n : HV.form.isometryGroup) =
      (ψ.isometryGroupCongrOfSMul c hψ).symm n :=
  Subgroup.coe_congrOfMapEq_symm_apply _ _ n

-- Not `@[simp]`: with this in the simp set, `coe_besselUnipotentCongr_symm_apply` above is
-- provable by `simp`, which the `simpNF` linter rejects.
/-- The inverse of the transport of `N` along `ψ` is the transport along `ψ⁻¹`. -/
theorem besselUnipotentCongr_symm (hx : ∀ k, ψ (f.x k) = f'.x k) :
    (f.besselUnipotentCongr f' ψ c hψ hx).symm =
      f'.besselUnipotentCongr f ψ.symm c⁻¹
        (ψ.form_symm_apply_eq_inv_smul c hψ)
        fun k ↦ by rw [← hx, LinearEquiv.symm_apply_apply] :=
  MulEquiv.ext fun n ↦ Subtype.ext (by
    simp [LinearEquiv.isometryGroupCongrOfSMul_symm])

/-- The transport of `N` along the identity is the identity. -/
@[simp]
theorem besselUnipotentCongr_refl :
    f.besselUnipotentCongr f (LinearEquiv.refl K V) 1 (by simp) (by simp) =
      MulEquiv.refl _ :=
  MulEquiv.ext fun n ↦ Subtype.ext (by
    simp)

/-- The transport of `N` along a composite is the composite of the transports. -/
theorem besselUnipotentCongr_trans (hx : ∀ k, ψ (f.x k) = f'.x k)
    (hx' : ∀ k, ψ' (f'.x k) = f''.x k) :
    (f.besselUnipotentCongr f' ψ c hψ hx).trans (f'.besselUnipotentCongr f'' ψ' d hψ' hx') =
      f.besselUnipotentCongr f'' (ψ.trans ψ') (d * c)
        (fun x y ↦ by simp [hψ', hψ, mul_assoc]) fun k ↦ by simp [hx, hx'] :=
  MulEquiv.ext fun n ↦ Subtype.ext (by
    simp only [MulEquiv.trans_apply, coe_besselUnipotentCongr_apply]
    rw [← MulEquiv.trans_apply, LinearEquiv.isometryGroupCongrOfSMul_trans])

/-- A linear equivalence carrying the frame vectors of `f` to those of `f'` carries the
vectors `characterVector` of the Bessel coordinate of `f` to those of `f'`. -/
theorem apply_characterVector (hx : ∀ k, ψ (f.x k) = f'.x k) (he : ψ f.e = f'.e) (k : Fin r) :
    ψ (f.characterVector k) = f'.characterVector k := by
  by_cases h : (k : ℕ) + 1 < r
  · rw [f.characterVector_of_lt h, f'.characterVector_of_lt h, hx]
  · have h' : (k : ℕ) + 1 = r := by omega
    rw [f.characterVector_of_add_one_eq h', f'.characterVector_of_add_one_eq h', he]

/-- The dual vector `y'ₖ` of `f'` pairs with the image under `ψ` of the flag of `f` as `yₖ`
pairs with the flag: both pair `xⱼ` to `δₖⱼ`. -/
private theorem form_y_apply_of_mem_spanFlag (hx : ∀ k, ψ (f.x k) = f'.x k) (k : Fin r) {j : ℕ}
    {z : V} (hz : z ∈ spanFlag K f.x j) : HV'.form (f'.y k) (ψ z) = HV.form (f.y k) z := by
  have hle : spanFlag K f.x j ≤
      LinearMap.ker ((HV'.form (f'.y k)).comp ψ.toLinearMap - HV.form (f.y k)) :=
    spanFlag_le_iff.2 fun l _ ↦ by
      simp [hx, f.isHyperbolicFrame.form_right_left, f'.isHyperbolicFrame.form_right_left]
  simpa [sub_eq_zero] using hle hz

/-- **Transport of the Bessel coordinate.** If a similitude `ψ : V ≅ V'` carries the
isotropic vectors `xₖ` and the line vector `e` of `f` to those of `f'`, then the coordinate of
`ψ n ψ⁻¹` for `f'` is the coordinate of `n` for `f`: `b'(ψ n ψ⁻¹) = b(n)`. The dual vectors
`yₖ` play no role: the coordinate only reads off the `xₖ`-components of the vectors
`n x₂ - x₂, …, n e - e`, which the flag already determines. -/
@[simp]
theorem besselCoordinate_besselUnipotentCongr (hx : ∀ k, ψ (f.x k) = f'.x k) (he : ψ f.e = f'.e)
    (n : f.besselUnipotent) :
    f'.besselCoordinate (f.besselUnipotentCongr f' ψ c hψ hx n) = f.besselCoordinate n := by
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_besselCoordinate, toAdd_besselCoordinate]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  -- Split `n v = (n v - v) + v` for `v = characterVector k`; `yₖ` and `y'ₖ` kill `v` and `ψ v`,
  -- and agree on `n v - v`, which lies in the flag.
  have hv : ((n : HV.form.isometryGroup) : V ≃ₗ[K] V) (f.characterVector k) =
      (((n : HV.form.isometryGroup) : V ≃ₗ[K] V) (f.characterVector k) - f.characterVector k) +
        f.characterVector k := by abel
  have hψv : ψ.symm (f'.characterVector k) = f.characterVector k := by
    rw [LinearEquiv.symm_apply_eq, apply_characterVector f f' ψ hx he]
  rw [coe_besselUnipotentCongr_apply, LinearEquiv.coe_isometryGroupCongrOfSMul_apply, hψv, hv]
  simp only [map_add, apply_characterVector f f' ψ hx he, form_y_characterVector,
    f.form_y_apply_of_mem_spanFlag f' ψ hx k (f.apply_characterVector_sub_mem_spanFlag n.prop k)]

end Unipotent

/-! ### Transport of the Bessel subgroup and its character -/

section Subgroup

include f f' in
/-- When two maps intertwine the isometric embeddings, scaling the ambient form by
`c` forces the same scaling on the smaller spaces. -/
theorem form_apply_apply_eq_mul_of_intertwine (φ : W → W') (ψ : V → V') (c : K)
    (hψ : ∀ x y, HV'.form (ψ x) (ψ y) = c * HV.form x y)
    (hi : ∀ w, ψ (i w) = i' (φ w)) (x y : W) :
    HW'.form (φ x) (φ y) = c * HW.form x y := by
  rw [← f'.map_app, ← hi, ← hi, hψ, f.map_app]

variable [RingHomInvPair σ σ] (φ : W ≃ₗ[K] W') (ψ : V ≃ₗ[K] V') (c : Kˣ)
  (hψ : ∀ x y, HV'.form (ψ x) (ψ y) = c * HV.form x y)
  (φ' : W' ≃ₗ[K] W'') (ψ' : V' ≃ₗ[K] V'') (d : Kˣ)
  (hψ' : ∀ x y, HV''.form (ψ' x) (ψ' y) = d * HV'.form x y)

/-- **Transport of the embedding of `U(W)`.** If similitudes `φ : W ≅ W'` and
`ψ : V ≅ V'` intertwine the embeddings `i` and `i'`, then the embedding of `U(W')` attached to a
frame `f'` sends `φ g φ⁻¹` to `ψ ι(g) ψ⁻¹`, where `ι` is the embedding of `U(W)` attached to a
frame `f`. No compatibility of the frames is needed: these embeddings only depend on `i` and `i'`,
acting by the identity on the orthogonal complements. -/
theorem unitaryEmbedding_isometryGroupCongrOfSMul (hi : ∀ w, ψ (i w) = i' (φ w))
    (g : HW.form.isometryGroup) :
    f'.unitaryEmbedding ((φ.isometryGroupCongrOfSMul c
          (f.form_apply_apply_eq_mul_of_intertwine f' φ ψ c hψ hi)) g) =
      (ψ.isometryGroupCongrOfSMul c hψ) (f.unitaryEmbedding g) := by
  refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
  -- Write `v = ψ (i w + z)` along the model `W ⊥ (H^r ⊥ ⟨h e e⟩) ≅ V` of `f`, with `z ⊥ i W`;
  -- then `ψ z ⊥ i' W'`.
  obtain ⟨p, rfl⟩ : ∃ p, ψ (f.isometryEquiv p) = v :=
    ⟨f.isometryEquiv.symm (ψ.symm v), by simp only [LinearEquiv.apply_symm_apply,
      IsometryEquiv.apply_symm_apply]⟩
  have hc (w : W') : HV'.form (i' w) (ψ (relevantComplementMap K f.x f.y f.e p.2)) = 0 := by
    rw [← φ.apply_symm_apply w, ← hi, hψ, f.form_apply_relevantComplementMap, mul_zero]
  simp only [LinearEquiv.coe_isometryGroupCongrOfSMul_apply ψ, LinearEquiv.symm_apply_apply,
    unitaryEmbedding_isometryEquiv]
  simp only [isometryEquiv_apply, map_add, hi, unitaryEmbedding_apply_apply,
    LinearEquiv.coe_isometryGroupCongrOfSMul_apply, LinearEquiv.symm_apply_apply,
    f'.unitaryEmbedding_apply_of_forall_form_eq_zero _ hc]

/-- The smaller unitary group has the same embedding for every frame of a fixed pair. -/
theorem unitaryEmbedding_eq (f' : RelevantFrame HW HV i r) :
    f.unitaryEmbedding = f'.unitaryEmbedding := by
  ext g : 1
  simpa [LinearEquiv.isometryGroupCongrOfSMul_refl] using
    f'.unitaryEmbedding_isometryGroupCongrOfSMul f (LinearEquiv.refl K W)
    (LinearEquiv.refl K V) 1 (by simp) (fun _ ↦ rfl) g

/-- **The transport of the Bessel subgroup.** Similitudes `φ : W ≅ W'` and
`ψ : V ≅ V'` intertwining the embeddings and carrying the isotropic vectors `xₖ` of the frame `f`
to those of the frame `f'` induce the
isomorphism `(n, g) ↦ (ψ n ψ⁻¹, φ g φ⁻¹)` from the Bessel subgroup `N ⋊ U(W)` of `f` to that of
`f'`. It is compatible with the embeddings in `U(V) × U(W)` and `U(V') × U(W')`
(`TauCeti.SignedHermitianSpace.RelevantFrame.besselEmbedding_besselSubgroupCongr`) and, when `ψ`
also sends the line vector `e` of `f` to that of `f'`, with the Bessel characters
(`TauCeti.SignedHermitianSpace.RelevantFrame.besselCharacter_besselSubgroupCongr`). -/
noncomputable def besselSubgroupCongr (hi : ∀ w, ψ (i w) = i' (φ w))
    (hx : ∀ k, ψ (f.x k) = f'.x k) :
    f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup ≃*
      f'.besselUnipotent ⋊[f'.besselAction] HW'.form.isometryGroup :=
  SemidirectProduct.congr (f.besselUnipotentCongr f' ψ c hψ hx)
    (φ.isometryGroupCongrOfSMul c
      (f.form_apply_apply_eq_mul_of_intertwine f' φ ψ c hψ hi))
    fun g ↦
      MulEquiv.ext fun n ↦ Subtype.ext <| by
        simp [unitaryEmbedding_isometryGroupCongrOfSMul f f' φ ψ c hψ hi]

/-- The transport of the Bessel subgroup acts on `N` by conjugation with `ψ`. -/
@[simp]
theorem besselSubgroupCongr_left (hi : ∀ w, ψ (i w) = i' (φ w))
    (hx : ∀ k, ψ (f.x k) = f'.x k) (p : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup) :
    (f.besselSubgroupCongr f' φ ψ c hψ hi hx p).left =
      f.besselUnipotentCongr f' ψ c hψ hx p.left :=
  (rfl)

/-- The transport of the Bessel subgroup acts on `U(W)` by conjugation with `φ`. -/
@[simp]
theorem besselSubgroupCongr_right (hi : ∀ w, ψ (i w) = i' (φ w))
    (hx : ∀ k, ψ (f.x k) = f'.x k) (p : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup) :
    (f.besselSubgroupCongr f' φ ψ c hψ hi hx p).right =
      (φ.isometryGroupCongrOfSMul c
        (f.form_apply_apply_eq_mul_of_intertwine f' φ ψ c hψ hi)) p.right :=
  (rfl)

/-- The inverse of the transport of the Bessel subgroup acts on `N'` by conjugation with `ψ⁻¹`. -/
@[simp]
theorem besselSubgroupCongr_symm_left (hi : ∀ w, ψ (i w) = i' (φ w))
    (hx : ∀ k, ψ (f.x k) = f'.x k)
    (p : f'.besselUnipotent ⋊[f'.besselAction] HW'.form.isometryGroup) :
    ((f.besselSubgroupCongr f' φ ψ c hψ hi hx).symm p).left =
      (f.besselUnipotentCongr f' ψ c hψ hx).symm p.left :=
  (rfl)

/-- The inverse of the transport of the Bessel subgroup acts on `U(W')` by conjugation with
`φ⁻¹`. -/
@[simp]
theorem besselSubgroupCongr_symm_right (hi : ∀ w, ψ (i w) = i' (φ w))
    (hx : ∀ k, ψ (f.x k) = f'.x k)
    (p : f'.besselUnipotent ⋊[f'.besselAction] HW'.form.isometryGroup) :
    ((f.besselSubgroupCongr f' φ ψ c hψ hi hx).symm p).right =
      (φ.isometryGroupCongrOfSMul c
        (f.form_apply_apply_eq_mul_of_intertwine f' φ ψ c hψ hi)).symm p.right :=
  (rfl)

/-- **Transport of the embedded Bessel subgroup.** The transport of the Bessel subgroup is the
restriction of conjugation by `(ψ, φ)` on `U(V) × U(W)`: the embedding of `f'` sends the transport
of `p` to the conjugate of the image of `p` under the embedding of `f`. -/
theorem besselEmbedding_besselSubgroupCongr (hi : ∀ w, ψ (i w) = i' (φ w))
    (hx : ∀ k, ψ (f.x k) = f'.x k) (p : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup) :
    f'.besselEmbedding (f.besselSubgroupCongr f' φ ψ c hψ hi hx p) =
      Prod.map (ψ.isometryGroupCongrOfSMul c hψ)
        (φ.isometryGroupCongrOfSMul c
          (f.form_apply_apply_eq_mul_of_intertwine f' φ ψ c hψ hi))
        (f.besselEmbedding p) := by
  simp [unitaryEmbedding_isometryGroupCongrOfSMul f f' φ ψ c hψ hi]

/-- **The embedded Bessel subgroups are conjugate.** Conjugation by `(ψ, φ)` carries the image of
the Bessel subgroup of `f` in `U(V) × U(W)` onto the image of that of `f'` in `U(V') × U(W')`. -/
theorem range_besselEmbedding_eq_map (hi : ∀ w, ψ (i w) = i' (φ w))
    (hx : ∀ k, ψ (f.x k) = f'.x k) :
    f'.besselEmbedding.range = f.besselEmbedding.range.map
      ((ψ.isometryGroupCongrOfSMul c hψ).toMonoidHom.prodMap
        (φ.isometryGroupCongrOfSMul c
          (f.form_apply_apply_eq_mul_of_intertwine f' φ ψ c hψ hi)).toMonoidHom) := by
  let e := f.besselSubgroupCongr f' φ ψ c hψ hi hx
  rw [MonoidHom.map_range, ← MonoidHom.range_comp_of_surjective _ e.toMonoidHom e.surjective]
  exact congrArg MonoidHom.range
    (MonoidHom.ext (f.besselEmbedding_besselSubgroupCongr f' φ ψ c hψ hi hx))

/-- **Transport of the Bessel character.** The Bessel character of `f'` attached to an additive
character `χ` of `K`, composed with the transport of the Bessel subgroup, is the Bessel character
of `f` attached to `χ`: `ν' ∘ transport = ν`. -/
@[simp]
theorem besselCharacter_besselSubgroupCongr {A : Type*} [Monoid A] (χ : AddChar K A)
    (hi : ∀ w, ψ (i w) = i' (φ w)) (hx : ∀ k, ψ (f.x k) = f'.x k) (he : ψ f.e = f'.e)
    (p : f.besselUnipotent ⋊[f.besselAction] HW.form.isometryGroup) :
    f'.besselCharacter χ (f.besselSubgroupCongr f' φ ψ c hψ hi hx p) =
      f.besselCharacter χ p := by
  rw [besselCharacter_apply, besselCharacter_apply, besselSubgroupCongr_left,
    besselCoordinate_besselUnipotentCongr f f' ψ c hψ hx he]

/-- The transport of the Bessel subgroup along the identity is the identity. -/
@[simp]
theorem besselSubgroupCongr_refl :
    f.besselSubgroupCongr f (LinearEquiv.refl K W) (LinearEquiv.refl K V) 1
      (by simp) (by simp) (by simp) = MulEquiv.refl _ :=
  MulEquiv.ext fun p ↦ by ext <;> simp

/-- The inverse of the transport of the Bessel subgroup along `(φ, ψ)` is the transport along
`(φ⁻¹, ψ⁻¹)`. -/
theorem besselSubgroupCongr_symm (hi : ∀ w, ψ (i w) = i' (φ w))
    (hx : ∀ k, ψ (f.x k) = f'.x k) :
    (f.besselSubgroupCongr f' φ ψ c hψ hi hx).symm =
      f'.besselSubgroupCongr f φ.symm ψ.symm c⁻¹
        (ψ.form_symm_apply_eq_inv_smul c hψ)
        (fun w ↦ by rw [LinearEquiv.symm_apply_eq, hi, LinearEquiv.apply_symm_apply])
        fun k ↦ by rw [← hx, LinearEquiv.symm_apply_apply] :=
  MulEquiv.ext fun p ↦ by ext <;> simp

/-- The transport of the Bessel subgroup along a composite is the composite of the transports. -/
theorem besselSubgroupCongr_trans (hi : ∀ w, ψ (i w) = i' (φ w))
    (hx : ∀ k, ψ (f.x k) = f'.x k) (hi' : ∀ w, ψ' (i' w) = i'' (φ' w))
    (hx' : ∀ k, ψ' (f'.x k) = f''.x k) :
    (f.besselSubgroupCongr f' φ ψ c hψ hi hx).trans
        (f'.besselSubgroupCongr f'' φ' ψ' d hψ' hi' hx') =
      f.besselSubgroupCongr f'' (φ.trans φ') (ψ.trans ψ') (d * c)
        (fun x y ↦ by simp [hψ', hψ, mul_assoc])
        (fun w ↦ by simp [hi, hi'])
        (fun k ↦ by simp [hx, hx']) :=
  MulEquiv.ext fun p ↦ by ext <;> simp

end Subgroup

/-! ### Change of frame on a fixed pair -/

section FrameChange

variable [RingHomInvPair σ σ] (f₂ : RelevantFrame HW HV i r)

/-- **Change of frame on a fixed pair.** If an element `g` of `U(V)` fixes `i W` pointwise and
carries the isotropic vectors `xₖ` of a frame `f` of a relevant pair to those of a frame `f₂` of
the same pair, then conjugation by `(g, 1)` carries the embedded Bessel subgroup of `f` in
`U(V) × U(W)` onto that of `f₂`. Such a `g`, carrying the whole frame `f` to `f₂`, exists whenever
the line vectors of the frames have the same norm
(`TauCeti.SignedHermitianSpace.RelevantFrame.isometryEquivOfFormEq`); if `g` also carries the line
vector of `f` to that of `f₂`, the Bessel characters correspond
(`TauCeti.SignedHermitianSpace.RelevantFrame.besselCharacter_besselSubgroupCongr`). -/
theorem range_besselEmbedding_eq_map_conj (g : HV.form.isometryGroup)
    (hi : ∀ w, (g : V ≃ₗ[K] V) (i w) = i w) (hx : ∀ k, (g : V ≃ₗ[K] V) (f.x k) = f₂.x k) :
    f₂.besselEmbedding.range =
      f.besselEmbedding.range.map (MulAut.conj (g, (1 : HW.form.isometryGroup))).toMonoidHom := by
  rw [f.range_besselEmbedding_eq_map f₂ (LinearEquiv.refl K W) g.val 1
    (HV.form.isometryGroup_map_app_eq_one_smul K g) hi hx]
  congr 1
  ext p <;> simp [MulAut.conj_apply]

end FrameChange

end RelevantFrame

end SignedHermitianSpace

end TauCeti
