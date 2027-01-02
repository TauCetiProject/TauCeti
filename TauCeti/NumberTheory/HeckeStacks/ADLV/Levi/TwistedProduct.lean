/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.GroupTheory.GroupAction.BisetProduct
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.IwahoriFiltration
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.TwistedConj

/-!
# The twisted-product comparison for affine Deligne–Lusztig cells

Let `σ` be an endomorphism of a group `H`, let `J ≤ I` be subgroups and let `w : H`. The *twisted
cell* of `I` is `I w σ(I)` (`TauCeti.ADLV.twistedCell σ I w`), the double coset `I w I` when
`σ(I) = I`. It is stable under the twisted conjugation `x ↦ i * x * (σ i)⁻¹` by `I`, so there is a
map from the *twisted product*

`I ×^J (J w σ(J)) → I w σ(I)`, `[i, m] ↦ i * m * (σ i)⁻¹`,

where `(i * j, m)` is identified with `(i, j * m * (σ j)⁻¹)` for `j ∈ J`
(`TauCeti.ADLV.TwistedProduct`, `TauCeti.ADLV.TwistedProduct.toCell`). It is surjective exactly when
every element of the cell of `I` is `σ`-conjugate under `I` to an element of the cell of `J`.

This file studies the map for `J = M ∩ I`, where `I = F 0` is the first step of an Iwahori
filtration (`TauCeti.ADLV.IsIwahoriFiltration`) with respect to `M`, `U` and `V`. For an Iwahori
subgroup `I` and a parabolic subgroup `P = M U`, the element `w` is a `P`-alcove element when
`φ(x) = w * σ x * w⁻¹` preserves `M` and `φ(U ∩ I) ⊆ U ∩ I`, and then `V ∩ I ⊆ φ(V ∩ I)` for the
opposite unipotent radical `V`. In this case the theorem of Görtz, Haines, Kottwitz and Reuman, in
the twisted form of Görtz, He and Nie, says that the map is surjective. The results are:

* for a complete group `H`, an open `I`, closed `F r` that shrink to the identity together with
  their images `σ(F r)`, and a closed `M`, the map is surjective when `φ(M ∩ I) ⊆ M` and Lang's
  theorem holds on the steps `U ∩ F r` and `V ∩ F r`, for the twists of `σ` by the elements of the
  cell of `J`, for `r = 0` and for arbitrarily large `r`;
* for any subgroup `I` that is the product `(U ∩ I) (M ∩ I) (V ∩ I)`, when `M` normalizes `U` and
  `V`, the map `(u, a, v) ↦ u * a * v` is injective on `U × M × V`, and `φ` maps `U ∩ I`, `M ∩ I`
  and `V ∩ I` into `U`, `M` and `V`, two classes `[i, m]` and `[i', m']` with the same image have
  second coordinates that are `σ`-conjugate under `J`.

The conditions are on `φ` and not on `σ`, which need not preserve `M`: for a Levi subgroup
`M = x M_J x⁻¹` with `M_J` stable under `σ`, it is `x⁻¹ * w * σ x ∈ M_J` that gives `φ(M) ⊆ M`.

## Main definitions

* `TauCeti.ADLV.twistedCell σ J w`: the set `J w σ(J)`.
* `TauCeti.ADLV.TwistedProduct σ w hJ`: the twisted product `I ×^J (J w σ(J))`, for `hJ : J ≤ I`.
* `TauCeti.ADLV.TwistedProduct.lift`: the map out of the twisted product induced by a balanced map.
* `TauCeti.ADLV.TwistedProduct.toCell`: the comparison map `[i, m] ↦ i * m * (σ i)⁻¹`.

## Main results

* `TauCeti.ADLV.TwistedProduct.mk_mul_inclusion`: the balancing relation.
* `TauCeti.ADLV.TwistedProduct.mk_eq_mk_iff`: when two pairs define the same class.
* `TauCeti.ADLV.TwistedProduct.eq_lift_iff`: the universal property of the twisted product.
* `TauCeti.ADLV.IsIwahoriFiltration.toCell_surjective`: surjectivity of the comparison map.
* `TauCeti.ADLV.TwistedProduct.exists_mul_mul_inv_eq_of_toCell_eq`: second coordinates in a fibre.

## References

* U. Görtz, T. J. Haines, R. E. Kottwitz and D. C. Reuman, *Affine Deligne–Lusztig varieties in
  affine flag varieties*, Compositio Math. **146** (2010), 1339–1382, Theorem 2.1.2.
* U. Görtz, X. He and S. Nie, *P-alcoves and non-emptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. **48** (2015), 647–665, §3.3 and Theorem 3.3.1.
-/

public section

open Filter Topology MonoidHom Subgroup

namespace TauCeti.ADLV

variable {H : Type*} [Group H]

/-- The **twisted cell** `J w σ(J)` of an element `w`, for a subgroup `J` and an endomorphism `σ`.
-/
def twistedCell (σ : H →* H) (J : Subgroup H) (w : H) : Set H :=
  DoubleCoset.doubleCoset w J (J.map σ)

variable {σ : H →* H} {I J : Subgroup H} {w : H}

/-- The definition of the twisted cell, as the double coset `J w σ(J)`. -/
theorem twistedCell_def : twistedCell σ J w = DoubleCoset.doubleCoset w J (J.map σ) :=
  (rfl)

/-- The elements of the twisted cell are the products `a * w * σ b` with `a` and `b` in `J`. -/
theorem mem_twistedCell_iff {x : H} :
    x ∈ twistedCell σ J w ↔ ∃ a ∈ J, ∃ b ∈ J, a * w * σ b = x := by
  simp [twistedCell_def, DoubleCoset.mem_doubleCoset, eq_comm]

/-- If `σ(J) = J`, then the twisted cell of `J` is an ordinary double coset. -/
theorem twistedCell_eq_doubleCoset (hJ : J.map σ = J) :
    twistedCell σ J w = DoubleCoset.doubleCoset w J J := by
  rw [twistedCell_def, hJ]

/-- If `J ≤ σ(J)`, then the double coset `J w J` is contained in the twisted cell of `J`. -/
theorem doubleCoset_subset_twistedCell (hJ : J ≤ J.map σ) :
    DoubleCoset.doubleCoset w J J ⊆ twistedCell σ J w := fun x hx ↦ by
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  obtain ⟨c, hc, rfl⟩ := hJ hb
  exact mem_twistedCell_iff.mpr ⟨a, ha, c, hc, rfl⟩

/-- If `σ(J) ≤ J`, then the twisted cell of `J` is contained in the double coset `J w J`. -/
theorem twistedCell_subset_doubleCoset (hJ : J.map σ ≤ J) :
    twistedCell σ J w ⊆ DoubleCoset.doubleCoset w J J := fun x hx ↦ by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_twistedCell_iff.mp hx
  exact DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, σ b, hJ (mem_map_of_mem σ hb), rfl⟩

variable (σ J w) in
/-- The element `w` lies in its twisted cell. -/
@[simp]
theorem self_mem_twistedCell : w ∈ twistedCell σ J w :=
  mem_twistedCell_iff.mpr ⟨1, one_mem _, 1, one_mem _, by simp⟩

/-- A smaller subgroup has a smaller twisted cell. -/
theorem twistedCell_mono (h : J ≤ I) : twistedCell σ J w ⊆ twistedCell σ I w := fun x hx ↦ by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_twistedCell_iff.mp hx
  exact mem_twistedCell_iff.mpr ⟨a, h ha, b, h hb, rfl⟩

/-- A twisted cell of `J` is stable under left multiplication by `J`. -/
theorem mul_mem_twistedCell_iff {a x : H} (ha : a ∈ J) :
    a * x ∈ twistedCell σ J w ↔ x ∈ twistedCell σ J w := by
  rw [twistedCell_def, DoubleCoset.mul_mem_doubleCoset_iff ha]

/-- A twisted cell of `J` is stable under twisted conjugation by `J`. -/
theorem twistedConjugate_mem_twistedCell_iff {g x : H} (hg : g ∈ J) :
    σ.twistedConjugate x g ∈ twistedCell σ J w ↔ x ∈ twistedCell σ J w := by
  simpa [twistedCell_def] using
    twistedConjugate_mul_mem_doubleCoset_iff hg (mem_map_of_mem σ hg) x w 1

/-- A twisted cell of `J` is stable under `x ↦ g * x * (σ g)⁻¹` for `g ∈ J`. -/
theorem mul_mul_inv_mem_twistedCell {g x : H} (hg : g ∈ J) (hx : x ∈ twistedCell σ J w) :
    g * x * (σ g)⁻¹ ∈ twistedCell σ J w := by
  simpa using (twistedConjugate_mem_twistedCell_iff (inv_mem hg)).mpr hx

/-! ### Conjugation by the elements of a cell -/

section Conj

variable {K K' : Subgroup H}

/-- If `x ↦ w * σ x * w⁻¹` maps `K` into `K'`, and `J` normalizes `K` and `K'`, then
`x ↦ m * σ x * m⁻¹` maps `K` into `K'` for every `m` in the twisted cell `J w σ(J)`. -/
theorem conj_mem_of_mem_twistedCell (hK : J ≤ normalizer K) (hK' : J ≤ normalizer K')
    (h : ∀ x ∈ K, w * σ x * w⁻¹ ∈ K') {m x : H} (hm : m ∈ twistedCell σ J w) (hx : x ∈ K) :
    m * σ x * m⁻¹ ∈ K' := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_twistedCell_iff.mp hm
  convert (mem_normalizer_iff.mp (hK' ha) _).mp (h _ ((mem_normalizer_iff.mp (hK hb) x).mp hx))
    using 1
  simp [mul_assoc]

/-- If `K` is contained in the image of `K'` under `x ↦ w * σ x * w⁻¹`, and `J` normalizes `K` and
`K'`, then `K` is contained in the image of `K'` under `x ↦ m * σ x * m⁻¹` for every `m` in the
twisted cell `J w σ(J)`. -/
theorem exists_conj_eq_of_mem_twistedCell (hK : J ≤ normalizer K) (hK' : J ≤ normalizer K')
    (h : ∀ x ∈ K, ∃ z ∈ K', w * σ z * w⁻¹ = x) {m x : H} (hm : m ∈ twistedCell σ J w)
    (hx : x ∈ K) : ∃ z ∈ K', m * σ z * m⁻¹ = x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_twistedCell_iff.mp hm
  obtain ⟨z, hz, hzx⟩ := h _ ((mem_normalizer_iff''.mp (hK ha) x).mp hx)
  refine ⟨b⁻¹ * z * b, (mem_normalizer_iff''.mp (hK' hb) z).mp hz, ?_⟩
  calc a * w * σ b * σ (b⁻¹ * z * b) * (a * w * σ b)⁻¹ = a * (w * σ z * w⁻¹) * a⁻¹ := by
        simp [mul_assoc]
    _ = x := by rw [hzx]; simp [mul_assoc]

/-- If `K` contains `J` and its image under `x ↦ w * σ x * w⁻¹`, then the twisted cell `J w σ(J)` is
contained in the coset `K w`. -/
theorem mul_inv_mem_of_mem_twistedCell (hJ : J ≤ K) (h : ∀ x ∈ J, w * σ x * w⁻¹ ∈ K) {m : H}
    (hm : m ∈ twistedCell σ J w) : m * w⁻¹ ∈ K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_twistedCell_iff.mp hm
  rw [mul_assoc a, mul_assoc a]
  exact mul_mem (hJ ha) (h b hb)

/-- The twisted cell of `K ⊓ I` is closed when `K` is closed, `I` is open and `x ↦ w * σ x * w⁻¹`
maps `K ⊓ I` into `K`. -/
theorem isClosed_twistedCell [TopologicalSpace H] [ContinuousMul H] (hK : IsClosed (K : Set H))
    (hI : IsOpen (I : Set H)) (h : ∀ x ∈ K ⊓ I, w * σ x * w⁻¹ ∈ K) :
    IsClosed (twistedCell σ (K ⊓ I) w) := by
  have hsub {m : H} (hm : m ∈ twistedCell σ (K ⊓ I) w) : m * w⁻¹ ∈ K :=
    mul_inv_mem_of_mem_twistedCell inf_le_left h hm
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  have hxK : x * w⁻¹ ∈ K :=
    closure_minimal (fun m hm ↦ hsub hm) (hK.preimage (continuous_mul_const w⁻¹)) hx
  obtain ⟨y, hyI, hy⟩ := mem_closure_iff.mp hx _ (hI.preimage (continuous_mul_const x⁻¹))
    (by simp)
  have hyx : y * x⁻¹ ∈ K ⊓ I := by
    have : y * x⁻¹ = y * w⁻¹ * (x * w⁻¹)⁻¹ := by group
    exact mem_inf.mpr ⟨this ▸ mul_mem (hsub hy) (inv_mem hxK), hyI⟩
  exact (mul_mem_twistedCell_iff hyx).mp (by rwa [inv_mul_cancel_right])

end Conj

/-! ### The twisted product -/

/-- The right action of `J` on `I` by multiplication. -/
private abbrev rightAction (hJ : J ≤ I) : MulAction Jᵐᵒᵖ I :=
  MulAction.compHom I (MonoidHom.op (inclusion hJ))

private theorem op_smul_eq_mul_inclusion (hJ : J ≤ I) (j : J) (i : I) :
    letI := rightAction hJ
    MulOpposite.op j • i = i * inclusion hJ j :=
  rfl

variable (σ J w) in
/-- The operation `j • m = j * m * (σ j)⁻¹` of `J` on its twisted cell. -/
private abbrev cellSMul : SMul J (twistedCell σ J w) where
  smul j m := ⟨j * m * (σ j)⁻¹, mul_mul_inv_mem_twistedCell j.property m.property⟩

private theorem cell_smul_eq (j : J) (m : twistedCell σ J w) :
    letI := cellSMul σ J w
    j • m = ⟨j * m * (σ j)⁻¹, mul_mul_inv_mem_twistedCell j.property m.property⟩ :=
  rfl

variable (σ J w) in
/-- The action `j • m = j * m * (σ j)⁻¹` of `J` on its twisted cell. -/
private abbrev cellAction : MulAction J (twistedCell σ J w) where
  toSMul := cellSMul σ J w
  one_smul m := by simp [cell_smul_eq]
  mul_smul j k m := by simp [cell_smul_eq, mul_assoc]

variable (σ w) in
/-- The **twisted product** `I ×^J (J w σ(J))` for `J ≤ I`: the quotient of `I × J w σ(J)` by the
relation `(i * j, m) ∼ (i, j * m * (σ j)⁻¹)` for `j ∈ J`. It is the balanced product of `I`, with
the right multiplication by `J`, and the twisted cell, with the twisted conjugation by `J`. -/
def TwistedProduct (hJ : J ≤ I) : Type _ :=
  letI := rightAction hJ
  letI := cellAction σ J w
  BisetProduct J I (twistedCell σ J w)

namespace TwistedProduct

/- The twisted product, its class map `mk` and `lift` are by definition those of `BisetProduct` for
the two actions above. The proofs of `mk_eq_mk_iff`, `ind` and `lift_mk` use this and apply the
lemma of `BisetProduct` of the same name. The later results only use these three. -/

variable {hJ : J ≤ I}

variable (hJ) in
/-- The class `[i, m]` of a pair in the twisted product. -/
def mk (i : I) (m : twistedCell σ J w) : TwistedProduct σ w hJ :=
  letI := rightAction hJ
  letI := cellAction σ J w
  BisetProduct.mk J i m

/-- Two pairs `(i, m)` and `(i', m')` have the same class exactly when `i = i' * j` and
`m' = j * m * (σ j)⁻¹` for some `j ∈ J`. -/
theorem mk_eq_mk_iff {i i' : I} {m m' : twistedCell σ J w} :
    mk hJ i m = mk hJ i' m' ↔ ∃ j ∈ J, (i' * j : H) = i ∧ (m' : H) = j * m * (σ j)⁻¹ := by
  let := rightAction hJ
  let := cellAction σ J w
  refine BisetProduct.mk_eq_mk_iff.trans ?_
  simp [op_smul_eq_mul_inclusion, cell_smul_eq, Subtype.ext_iff, and_left_comm]

/-- **The balancing relation** `[i * j, m] = [i, j * m * (σ j)⁻¹]` for `j ∈ J`. -/
@[simp]
theorem mk_mul_inclusion (i : I) (j : J) (m : twistedCell σ J w) :
    mk hJ (i * inclusion hJ j) m =
      mk hJ i ⟨j * m * (σ j)⁻¹, mul_mul_inv_mem_twistedCell j.property m.property⟩ :=
  mk_eq_mk_iff.mpr ⟨j, j.property, by simp, rfl⟩

/-- A property of the twisted product holds everywhere once it holds for the class of every pair. -/
@[elab_as_elim]
theorem ind {motive : TwistedProduct σ w hJ → Prop} (h : ∀ i m, motive (mk hJ i m))
    (p : TwistedProduct σ w hJ) : motive p :=
  letI := rightAction hJ
  letI := cellAction σ J w
  BisetProduct.ind h p

/-- Every element of the twisted product is the class of a pair. -/
theorem mk_surjective : Function.Surjective
    (Function.uncurry (mk hJ) : I × twistedCell σ J w → TwistedProduct σ w hJ) := fun p ↦ by
  induction p using ind with | h i m => exact ⟨(i, m), rfl⟩

section Lift

variable {X : Type*} (f : I → twistedCell σ J w → X)
  (hf : ∀ (i : I) (j : J) (m : twistedCell σ J w), f (i * inclusion hJ j) m =
    f i ⟨j * m * (σ j)⁻¹, mul_mul_inv_mem_twistedCell j.property m.property⟩)

/-- A map `f` that is balanced, `f (i * j) m = f i (j * m * (σ j)⁻¹)` for `j ∈ J`, induces a map on
the twisted product. -/
def lift : TwistedProduct σ w hJ → X :=
  letI := rightAction hJ
  letI := cellAction σ J w
  BisetProduct.lift f fun j i m ↦ by rw [op_smul_eq_mul_inclusion, cell_smul_eq, hf]

@[simp]
theorem lift_mk (i : I) (m : twistedCell σ J w) : lift f hf (mk hJ i m) = f i m :=
  letI := rightAction hJ
  letI := cellAction σ J w
  BisetProduct.lift_mk _ _ i m

/-- **The universal property**: a map out of the twisted product is the one induced by a balanced
map `f` exactly when it sends the class of every pair `(i, m)` to `f i m`. -/
theorem eq_lift_iff {g : TwistedProduct σ w hJ → X} :
    g = lift f hf ↔ ∀ i m, g (mk hJ i m) = f i m := by
  refine ⟨fun h i m ↦ by rw [h, lift_mk], fun h ↦ funext fun p ↦ ?_⟩
  induction p using ind with | h i m => rw [h, lift_mk]

end Lift

/-- The **comparison map** `[i, m] ↦ i * m * (σ i)⁻¹` from the twisted product `I ×^J (J w σ(J))` to
the twisted cell `I w σ(I)`. -/
def toCell : TwistedProduct σ w hJ → twistedCell σ I w :=
  lift (fun i m ↦ ⟨i * m * (σ i)⁻¹,
    mul_mul_inv_mem_twistedCell i.property (twistedCell_mono hJ m.property)⟩)
    fun i j m ↦ by simp [mul_assoc]

@[simp]
theorem coe_toCell_mk (i : I) (m : twistedCell σ J w) :
    (toCell (mk hJ i m) : H) = i * m * (σ i)⁻¹ := by
  rw [toCell, lift_mk]

/-- The comparison map is surjective exactly when every element of the twisted cell of `I` is
`σ`-conjugate by an element of `I` to an element of the twisted cell of `J`. -/
theorem toCell_surjective_iff :
    Function.Surjective (toCell : TwistedProduct σ w hJ → _) ↔
      ∀ y ∈ twistedCell σ I w, ∃ g ∈ I, σ.twistedConjugate y g ∈ twistedCell σ J w := by
  refine ⟨fun h y hy ↦ ?_, fun h ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨p, hp⟩ := h ⟨y, hy⟩
    induction p using ind with
    | h i m =>
      refine ⟨i, i.property, ?_⟩
      have hy : (i * m * (σ i)⁻¹ : H) = y := (coe_toCell_mk i m).symm.trans (congrArg _ hp)
      simp [← hy, mul_assoc]
  · obtain ⟨g, hg, hgy⟩ := h y hy
    exact ⟨mk hJ ⟨g, hg⟩ ⟨_, hgy⟩, Subtype.ext (by simp [mul_assoc])⟩

/-- Two classes `[i, m]` and `[i', m']` have the same image exactly when twisted conjugation by
`i'⁻¹ * i` carries `m` to `m'`. -/
theorem toCell_mk_eq_toCell_mk_iff {i i' : I} {m m' : twistedCell σ J w} :
    toCell (mk hJ i m) = toCell (mk hJ i' m') ↔
      (i' : H)⁻¹ * i * m * (σ ((i' : H)⁻¹ * i))⁻¹ = m' := by
  have : (i' : H)⁻¹ * i * m * (σ ((i' : H)⁻¹ * i))⁻¹ =
      (i' : H)⁻¹ * (i * m * (σ i)⁻¹) * σ i' := by
    simp [mul_assoc]
  rw [this, ← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, Subtype.ext_iff, coe_toCell_mk,
    coe_toCell_mk, mul_assoc (i' : H)]

/-- For `J = I` the map `[i, m] ↦ i * m * (σ i)⁻¹` is a bijection from the twisted product to the
twisted cell. -/
theorem toCell_bijective_self :
    Function.Bijective (toCell : TwistedProduct σ w (le_refl I) → twistedCell σ I w) := by
  refine ⟨fun p q hpq ↦ ?_, toCell_surjective_iff.mpr fun y hy ↦ ⟨1, one_mem _, by simpa⟩⟩
  induction p using ind with | h i m => ?_
  induction q using ind with | h i' m' => ?_
  exact mk_eq_mk_iff.mpr ⟨(i' : H)⁻¹ * i, mul_mem (inv_mem i'.property) i.property, by simp,
    (toCell_mk_eq_toCell_mk_iff.mp hpq).symm⟩

end TwistedProduct

/-! ### The fibres of the comparison map -/

section Fibre

variable {M U V : Subgroup H}

/-- Let `M` normalize `U` and `V`, let `(u, a, v) ↦ u * a * v` be injective on `U × M × V`, and let
`I` be the product `(U ⊓ I) (M ⊓ I) (V ⊓ I)`. Let `φ(x) = w * σ x * w⁻¹` map `U ⊓ I`, `M ⊓ I` and
`V ⊓ I` into `U`, `M` and `V`. If `i ∈ I` carries `m` to `m'`, both in the twisted cell of `M ⊓ I`,
then so does the factor of `i` in `M`. The factors of `i` in `U` and in `V` are fixed by the twists
of `σ` by `m'` and by `m`. -/
theorem exists_eq_mul_mul_of_mul_mul_inv_eq
    (hinj : Function.Injective fun p : U × M × V ↦ (p.1 * p.2.1 * p.2.2 : H))
    (hMU : M ≤ normalizer U) (hMV : M ≤ normalizer V)
    (hfac : ∀ x ∈ I, ∃ u ∈ U ⊓ I, ∃ a ∈ M ⊓ I, ∃ v ∈ V ⊓ I, u * a * v = x)
    (hwM : ∀ x ∈ M ⊓ I, w * σ x * w⁻¹ ∈ M) (hwU : ∀ x ∈ U ⊓ I, w * σ x * w⁻¹ ∈ U)
    (hwV : ∀ x ∈ V ⊓ I, w * σ x * w⁻¹ ∈ V) {i m m' : H} (hi : i ∈ I)
    (hm : m ∈ twistedCell σ (M ⊓ I) w) (hm' : m' ∈ twistedCell σ (M ⊓ I) w)
    (h : i * m * (σ i)⁻¹ = m') :
    ∃ u ∈ U ⊓ I, ∃ a ∈ M ⊓ I, ∃ v ∈ V ⊓ I, u * a * v = i ∧ a * m * (σ a)⁻¹ = m' ∧
      m' * σ u * m'⁻¹ = u ∧ m * σ v * m⁻¹ = v := by
  obtain ⟨u, hu, a, ha, v, hv, rfl⟩ := hfac i hi
  have hJM : M ⊓ I ≤ M := inf_le_left
  have hnorm {K : Subgroup H} (hK : M ≤ normalizer K) :
      M ⊓ I ≤ normalizer (K ⊓ I : Subgroup H) :=
    (inf_le_inf hK le_normalizer).trans inf_normalizer_le_normalizer_inf
  have hu' := conj_mem_of_mem_twistedCell (hnorm hMU) (hJM.trans hMU) hwU hm' hu
  have hv' := conj_mem_of_mem_twistedCell (hnorm hMV) (hJM.trans hMV) hwV hm hv
  have ha' : m' * σ a * m⁻¹ ∈ M := by
    have : m' * σ a * m⁻¹ = m' * w⁻¹ * (w * σ a * w⁻¹) * (m * w⁻¹)⁻¹ := by group
    exact this ▸ mul_mem (mul_mem (mul_inv_mem_of_mem_twistedCell hJM hwM hm') (hwM a ha))
      (inv_mem (mul_inv_mem_of_mem_twistedCell hJM hwM hm))
  -- Both sides are products of elements of `U`, `M` and `V`.
  have key : u * a * v = m' * σ u * m'⁻¹ * (m' * σ a * m⁻¹) * (m * σ v * m⁻¹) := by
    rw [mul_inv_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq] at h
    rw [h]
    simp [mul_assoc]
  have := @hinj (⟨u, hu.1⟩, ⟨a, ha.1⟩, ⟨v, hv.1⟩) (⟨_, hu'⟩, ⟨_, ha'⟩, ⟨_, hv'⟩) key
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
  refine ⟨u, hu, a, ha, v, hv, rfl, ?_, this.1.symm, this.2.2.symm⟩
  rw [mul_inv_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq]
  exact this.2.1

/-- **Fibres of the comparison map.** Let `M` normalize `U` and `V`, let `(u, a, v) ↦ u * a * v` be
injective on `U × M × V`, and let `I` be the product `(U ⊓ I) (M ⊓ I) (V ⊓ I)`. Let
`φ(x) = w * σ x * w⁻¹` map `U ⊓ I`, `M ⊓ I` and `V ⊓ I` into `U`, `M` and `V`. If `[i, m]` and
`[i', m']` have the same image, then `m` and `m'` are `σ`-conjugate by an element of `M ⊓ I`. -/
theorem TwistedProduct.exists_mul_mul_inv_eq_of_toCell_eq
    (hinj : Function.Injective fun p : U × M × V ↦ (p.1 * p.2.1 * p.2.2 : H))
    (hMU : M ≤ normalizer U) (hMV : M ≤ normalizer V)
    (hfac : ∀ x ∈ I, ∃ u ∈ U ⊓ I, ∃ a ∈ M ⊓ I, ∃ v ∈ V ⊓ I, u * a * v = x)
    (hwM : ∀ x ∈ M ⊓ I, w * σ x * w⁻¹ ∈ M) (hwU : ∀ x ∈ U ⊓ I, w * σ x * w⁻¹ ∈ U)
    (hwV : ∀ x ∈ V ⊓ I, w * σ x * w⁻¹ ∈ V) {i i' : I} {m m' : twistedCell σ (M ⊓ I) w}
    (h : toCell (mk inf_le_right i m) = toCell (mk inf_le_right i' m')) :
    ∃ j ∈ M ⊓ I, (j * m * (σ j)⁻¹ : H) = m' := by
  obtain ⟨-, -, a, ha, -, -, -, h, -⟩ := exists_eq_mul_mul_of_mul_mul_inv_eq hinj hMU hMV hfac
    hwM hwU hwV (mul_mem (inv_mem i'.property) i.property) m.property m'.property
    (toCell_mk_eq_toCell_mk_iff.mp h)
  exact ⟨a, ha, h⟩

end Fibre

/-! ### The comparison for a filtered group -/

namespace IsIwahoriFiltration

variable {F : ℕ → Subgroup H} {M U V : Subgroup H}
variable [UniformSpace H] [IsLeftUniformGroup H] [CompleteSpace H]

/-- **Surjectivity of the comparison map.** Let `F` be an Iwahori filtration of a complete group by
closed subgroups shrinking to the identity, with `F 0` open. Let `σ` be an endomorphism for which
the images `σ (F r)` also shrink to the identity, for instance a continuous one, let `M` be closed
and suppose that `x ↦ w * σ x * w⁻¹` maps `M ⊓ F 0` into `M`. If Lang's theorem holds on `U ⊓ F r`
and on `V ⊓ F r` for the twists of `σ` by the elements of the twisted cell of `M ⊓ F 0`, for all
terms `r` of a strictly increasing sequence that starts with `0`, then the comparison map for
`M ⊓ F 0 ≤ F 0` is surjective. -/
theorem toCell_surjective (hF : IsIwahoriFiltration F M U V)
    (hsmall : Tendsto (fun k ↦ (F k : Set H)) atTop (𝓝 1).smallSets)
    (hclosed : ∀ k, IsClosed (F k : Set H)) (hopen : IsOpen (F 0 : Set H))
    (hσ : Tendsto (fun k ↦ σ '' F k) atTop (𝓝 1).smallSets) (hMc : IsClosed (M : Set H))
    (hwM : ∀ x ∈ M ⊓ F 0, w * σ x * w⁻¹ ∈ M) {s : ℕ → ℕ} (hs : StrictMono s)
    (hs₀ : s 0 = 0)
    (hU : ∀ k, LangSurjOn σ (twistedCell σ (M ⊓ F 0) w) (U ⊓ F (s k)))
    (hV : ∀ k, LangSurjOn σ (twistedCell σ (M ⊓ F 0) w) (V ⊓ F (s k))) :
    Function.Surjective (TwistedProduct.toCell : TwistedProduct σ w (inf_le_right : M ⊓ F 0 ≤ F 0)
      → twistedCell σ (F 0) w) := by
  refine TwistedProduct.toCell_surjective_iff.mpr fun y hy ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_twistedCell_iff.mp hy
  obtain ⟨g, hg, h⟩ := hF.exists_twistedConjugate_mem hsmall hclosed hσ
    (isClosed_twistedCell hMc hopen hwM)
    (fun a ha m hm ↦ (mul_mem_twistedCell_iff ha).mpr hm) hs hs₀ hU hV
    (Set.mul_mem_mul (mul_mem hb ha) (self_mem_twistedCell σ (M ⊓ F 0) w))
  -- Twisted conjugation by `b⁻¹` moves the factor `σ b` to the left.
  have hbw : σ.twistedConjugate (a * w * σ b) b⁻¹ = b * a * w := by
    rw [twistedConjugate_apply, map_inv]
    group
  exact ⟨b⁻¹ * g, mul_mem (inv_mem hb) hg, by rwa [← twistedConjugate_twistedConjugate, hbw]⟩

end IsIwahoriFiltration

end TauCeti.ADLV
